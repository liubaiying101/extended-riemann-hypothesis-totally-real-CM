#!/usr/bin/env python3
"""Unit tests for scripts/seed-cache-get.py and scripts/publish-seed.py."""

import contextlib, hashlib, http.server, importlib.util, io, json, os, stat
import subprocess, sys, tempfile, threading, unittest, urllib.request
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
SEED_GET_PATH, PUBLISH_PATH = SCRIPTS_DIR / "seed-cache-get.py", SCRIPTS_DIR / "publish-seed.py"
DIRECT_OPEN = urllib.request.build_opener(urllib.request.ProxyHandler({})).open


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


seed_get, publish_seed = _load("seed_cache_get", SEED_GET_PATH), _load("publish_seed", PUBLISH_PATH)


def _git(repo: Path, *args: str) -> str:
    env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
    return subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=Test", "-c", "user.email=test@example.com", *args],
        env=env, check=True, capture_output=True, text=True,
    ).stdout.strip()


def _commit_file(repo: Path, name: str, text: str) -> str:
    (repo / name).write_text(text, encoding="utf-8")
    _git(repo, "add", name)
    _git(repo, "commit", "-m", name)
    return _git(repo, "rev-parse", "HEAD")


def _init_repo(root: Path) -> str:
    root.mkdir(exist_ok=True)
    _git(root, "init", "-b", "main")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.20.0\n", encoding="utf-8")
    (root / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
    (root / "lakefile.toml").write_text('name = "test"\n', encoding="utf-8")
    _git(root, "add", ".")
    _git(root, "commit", "-m", "initial")
    return _git(root, "rev-parse", "HEAD")


def _pack_fixture(src: Path, commit: str) -> tuple[str, list[Path], bytes, dict]:
    lean_dir = src / ".lake/build/lib/lean"
    lean_dir.mkdir(parents=True, exist_ok=True)
    payload = os.urandom(16 * 1024)
    (lean_dir / "Main.olean").write_bytes(payload)
    (lean_dir / "Main.setup.json").write_text('{"skip": true}\n', encoding="utf-8")
    (src / ".lake/build/root.setup.json").write_text('{"skip": true}\n', encoding="utf-8")
    pack_dir = src / "_packed"
    pack_dir.mkdir(exist_ok=True)
    tag = f"ci-cache-seed-{commit[:12]}"
    parts = publish_seed.pack_build_dir(src, pack_dir, tag, part_size="4096")
    meta = {"commit": commit, "pins_hash": seed_get.compute_pins_hash(src), "parts": [p.name for p in parts],
            "parts_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in parts}}
    return tag, parts, payload, meta


def _write_exec(path: Path, content: str) -> None:
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IEXEC)


class _RouteServer:
    def __init__(self) -> None:
        self.routes: dict[str, list[tuple[int, bytes]]] = {}
        self.requests: list[tuple[str, dict[str, str]]] = []
        outer = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                outer.requests.append((self.path, {k.lower(): v for k, v in self.headers.items()}))
                q = outer.routes.get(self.path)
                status, body = (404, b"") if not q else (q.pop(0) if len(q) > 1 else q[0])
                self.send_response(status)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *args):
                pass

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.base_url = f"http://127.0.0.1:{self.server.server_address[1]}"
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    def __enter__(self) -> "_RouteServer":
        self.thread.start()
        return self

    def __exit__(self, *exc) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=5)


class SeedCacheGetTests(unittest.TestCase):
    def test_pins_hash_agreement_and_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            commit = _init_repo(root)
            base = seed_get.compute_pins_hash(root)
            self.assertEqual((len(base), base), (64, publish_seed.compute_pins_hash(root, commit)))
            for rel in seed_get.PIN_FILES:
                orig = (root / rel).read_bytes()
                (root / rel).write_bytes(orig + b" ")
                self.assertNotEqual(seed_get.compute_pins_hash(root), base, rel)
                (root / rel).write_bytes(orig)
            out = subprocess.check_output([sys.executable, str(SEED_GET_PATH), "--root", str(root), "--print-pins-hash"], text=True)
            self.assertEqual(out.strip(), base)

    def test_exact_only_direct_url_and_404_miss(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            src, dst, gh_out = Path(tmp) / "src", Path(tmp) / "dst", Path(tmp) / "out.txt"
            c_seed = _init_repo(src)
            tag, parts, payload, meta = _pack_fixture(src, c_seed)
            self.assertGreater(len(parts), 1)
            dst.mkdir()
            _git(dst, "clone", str(src), ".")
            _commit_file(dst, "note.txt", "child\n")
            prefix = f"/o/r/releases/download/{tag}"
            with _RouteServer() as srv:
                srv.routes[f"{prefix}/seed-meta.json"] = [(200, json.dumps(meta).encode())]
                srv.routes.update({f"{prefix}/{p.name}": [(200, p.read_bytes())] for p in parts})
                env = {**os.environ, "GH_TOKEN": "secret-token"}
                with mock.patch.object(seed_get, "API_BASE", srv.base_url), \
                     mock.patch.object(seed_get, "DOWNLOAD_BASE", srv.base_url), \
                     mock.patch.object(seed_get.urlreq, "urlopen", DIRECT_OPEN), \
                     mock.patch.dict(os.environ, env, clear=True):
                    self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only", "--extra-commit", "", "--github-output", str(gh_out)]), 3)
                    self.assertEqual(gh_out.read_text(), "seeded=false\n")
                    gh_out.write_text("")
                    self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only", "--extra-commit", c_seed, "--github-output", str(gh_out)]), 0)
                    self.assertEqual(gh_out.read_text(), "seeded=true\n")
                self.assertTrue(all(not p.startswith("/repos/") and "authorization" not in h for p, h in srv.requests))
            self.assertEqual((dst / ".lake/build/lib/lean/Main.olean").read_bytes(), payload)
            self.assertFalse((dst / ".lake/build/lib/lean/Main.setup.json").exists())
            self.assertFalse((dst / ".lake/build/root.setup.json").exists())

    def test_lazy_fallback_ancestor_newest_and_fork_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            src, dst = Path(tmp) / "src", Path(tmp) / "dst"
            c_far = _init_repo(src)
            c_near = _commit_file(src, "a.txt", "1\n")
            c_head = _commit_file(src, "b.txt", "2\n")
            dst.mkdir()
            _git(dst, "clone", str(src), ".")
            tag_far, parts, payload, meta = _pack_fixture(src, c_far)
            tag_head, tag_near = f"ci-cache-seed-{c_head[:12]}", f"ci-cache-seed-{c_near[:12]}"
            tag_new, tag_old = "ci-cache-seed-" + "9" * 12, "ci-cache-seed-" + "8" * 12
            with _RouteServer() as srv:
                part_assets = [{"name": p.name, "browser_download_url": f"{srv.base_url}/p/{p.name}"} for p in parts]
                rel = lambda t, extra=(): {"tag_name": t, "assets": [{"name": "seed-meta.json", "browser_download_url": f"{srv.base_url}/m/{t}"}, *extra]}
                rels = [{"tag_name": "other", "assets": []}, {**rel("ci-cache-seed-draft0000000"), "draft": True},
                        rel(tag_new, part_assets), rel(tag_old, part_assets), rel(tag_far, part_assets), rel(tag_near), rel(tag_head)]
                srv.routes[f"/repos/{seed_get.DEFAULT_REPO}/releases?per_page=100"] = [(503, b"busy"), (200, json.dumps(rels).encode())]
                srv.routes[f"/m/{tag_head}"] = [(200, json.dumps({**meta, "commit": c_head[:12] + "0" * 28}).encode())]
                srv.routes[f"/m/{tag_near}"] = [(200, json.dumps({**meta, "commit": c_near, "pins_hash": "f" * 64}).encode())]
                srv.routes[f"/m/{tag_far}"] = [(200, json.dumps(meta).encode())]
                srv.routes[f"/m/{tag_new}"] = [(200, json.dumps({**meta, "commit": "9" * 40}).encode())]
                srv.routes[f"/m/{tag_old}"] = [(200, json.dumps({**meta, "commit": "8" * 40}).encode())]
                srv.routes.update({f"/p/{p.name}": [(200, p.read_bytes())] for p in parts})
                env = {k: v for k, v in os.environ.items() if k != "SEED_REPO"} | {"GH_TOKEN": "tok", "GITHUB_REPOSITORY": "fork/ignored"}
                with mock.patch.object(seed_get, "API_BASE", srv.base_url), mock.patch.object(seed_get.urlreq, "urlopen", DIRECT_OPEN), \
                     mock.patch.object(seed_get.time, "sleep"), mock.patch.dict(os.environ, env, clear=True):
                    self.assertEqual(seed_get.main(["--root", str(dst)]), 0)
                    self.assertEqual([p for p, _ in srv.requests if p.startswith("/m/")], [f"/m/{tag_head}", f"/m/{tag_near}", f"/m/{tag_far}"])
                    self.assertTrue(all(h.get("authorization") == ("Bearer tok" if p.startswith("/repos/") else None) for p, h in srv.requests))
                    # When all ancestors mismatch pins_hash, first API-order non-ancestor wins without fetching tag_old.
                    srv.routes[f"/m/{tag_far}"] = [(200, json.dumps({**meta, "pins_hash": "e" * 64}).encode())]
                    srv.requests.clear()
                    out = io.StringIO()
                    with contextlib.redirect_stdout(out):
                        self.assertEqual(seed_get.main(["--root", str(dst), "--force", "--dry-run"]), 0)
                    self.assertIn(f"{tag_new} (newest match", out.getvalue())
                    self.assertNotIn(f"/m/{tag_old}", [p for p, _ in srv.requests])
            self.assertEqual((dst / ".lake/build/lib/lean/Main.olean").read_bytes(), payload)

    def test_checksum_fail_closed_and_warm_build_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            src, dst, gh_out = Path(tmp) / "src", Path(tmp) / "dst", Path(tmp) / "out.txt"
            commit = _init_repo(src)
            tag, parts, payload, meta = _pack_fixture(src, commit)
            dst.mkdir()
            _git(dst, "clone", str(src), ".")
            prefix = f"/o/r/releases/download/{tag}"
            with _RouteServer() as srv, mock.patch.object(seed_get, "DOWNLOAD_BASE", srv.base_url), \
                 mock.patch.object(seed_get.urlreq, "urlopen", DIRECT_OPEN):
                srv.routes.update({f"{prefix}/{p.name}": [(200, p.read_bytes())] for p in parts})
                for bad in ({}, {p.name: "not-hex" for p in parts}):
                    srv.routes[f"{prefix}/seed-meta.json"] = [(200, json.dumps({**meta, "parts_sha256": bad}).encode())]
                    with contextlib.redirect_stderr(err := io.StringIO()):
                        self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only"]), 1)
                    self.assertIn("SHA-256", err.getvalue())
                raw0 = parts[0].read_bytes()
                srv.routes[f"{prefix}/seed-meta.json"] = [(200, json.dumps(meta).encode())]
                srv.routes[f"{prefix}/{parts[0].name}"] = [(200, bytes([raw0[0] ^ 0xFF]) + raw0[1:])]
                with contextlib.redirect_stderr(err := io.StringIO()):
                    self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only"]), 1)
                self.assertIn("SHA-256 mismatch", err.getvalue())
                self.assertFalse((dst / ".lake/build").exists())

                srv.routes[f"{prefix}/{parts[0].name}"] = [(200, raw0)]
                olean = dst / ".lake/build/lib/lean/Main.olean"
                olean.parent.mkdir(parents=True)
                olean.write_bytes(b"warm")
                srv.requests.clear()
                with contextlib.redirect_stdout(out := io.StringIO()):
                    self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only", "--github-output", str(gh_out)]), 0)
                self.assertEqual((srv.requests, olean.read_bytes(), gh_out.read_text()), ([], b"warm", "seeded=false\n"))
                self.assertIn("--force", out.getvalue())
                gh_out.write_text("")
                self.assertEqual(seed_get.main(["--repo", "o/r", "--root", str(dst), "--exact-only", "--force", "--github-output", str(gh_out)]), 0)
                self.assertEqual((olean.read_bytes(), gh_out.read_text()), (payload, "seeded=true\n"))

    def test_unpack_restricts_to_lake_build(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            src, dst, archive, bad = Path(tmp) / "src", Path(tmp) / "dst", Path(tmp) / "seed.tar.zst", Path(tmp) / "bad.tar.zst"
            (src / ".lake/build").mkdir(parents=True)
            dst.mkdir()
            (src / ".lake/build/ok.olean").write_bytes(b"ok")
            (src / "outside.txt").write_bytes(b"nope")
            subprocess.run(["tar", "--zstd", "-cf", str(archive), ".lake/build", "outside.txt"], cwd=src, check=True)
            seed_get.unpack_parts([archive], dst)
            self.assertEqual((dst / ".lake/build/ok.olean").read_bytes(), b"ok")
            self.assertFalse((dst / "outside.txt").exists())
            bad.write_bytes(b"not-zstd")
            with self.assertRaisesRegex(RuntimeError, r"remove partial \.lake/build"):
                seed_get.unpack_parts([bad], dst)


class PublishSeedTests(unittest.TestCase):
    def test_update_meta_only_default_commit_and_required_digests(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, bin_dir, uploaded, af = Path(tmp) / "repo", Path(tmp) / "bin", Path(tmp) / "meta.json", Path(tmp) / "a.json"
            commit = _init_repo(root)
            bin_dir.mkdir()
            tag = f"ci-cache-seed-{commit[:12]}"
            af.write_text(json.dumps({"assets": [
                {"name": "seed-meta.json", "digest": "sha256:" + "0" * 64},
                {"name": f"{tag}.tar.zst.part01", "digest": "sha256:" + "B" * 64},
                {"name": f"{tag}.tar.zst.part00", "digest": "sha256:" + "a" * 64},
            ]}))
            _write_exec(bin_dir / "gh", f"#!{sys.executable}\nimport shutil, sys\na=sys.argv[1:]\n"
                        f"if a[:2]==['release','view']: print(open({str(af)!r}).read())\n"
                        f"elif a[:2]==['release','upload']: shutil.copyfile(a[3], {str(uploaded)!r})\nelse: sys.exit(2)\n")
            env = {**os.environ, "PATH": f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}"}
            subprocess.run([sys.executable, str(PUBLISH_PATH), "--root", str(root), "--repo", "o/r", "--update-meta-only", tag], env=env, check=True, capture_output=True)
            self.assertEqual(json.loads(uploaded.read_text()), {
                "commit": commit, "pins_hash": seed_get.compute_pins_hash(root),
                "parts": [f"{tag}.tar.zst.part00", f"{tag}.tar.zst.part01"],
                "parts_sha256": {f"{tag}.tar.zst.part00": "a" * 64, f"{tag}.tar.zst.part01": "b" * 64},
            })
            af.write_text(json.dumps({"assets": [{"name": f"{tag}.tar.zst.part00", "digest": None}]}))
            fail = subprocess.run([sys.executable, str(PUBLISH_PATH), "--root", str(root), "--repo", "o/r", "--update-meta-only", tag], env=env, capture_output=True, text=True)
            self.assertTrue(fail.returncode != 0 and "sha256:" in fail.stderr)

    def test_atomic_publish_skip_when_exists_and_create(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, bin_dir, log = Path(tmp) / "repo", Path(tmp) / "bin", Path(tmp) / "calls.jsonl"
            commit = _init_repo(root)
            bin_dir.mkdir()
            tag = f"ci-cache-seed-{commit[:12]}"
            env = {**os.environ, "PATH": f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}"}
            _write_exec(bin_dir / "gh", "#!/bin/sh\nexit 0\n")
            out = subprocess.check_output([sys.executable, str(PUBLISH_PATH), "--root", str(root), "--repo", "o/r"], env=env, text=True)
            self.assertIn(f"Release {tag} already exists; skipping (delete it first to republish).", out)
            (root / ".lake/build").mkdir(parents=True)
            (root / ".lake/build/a.olean").write_bytes(b"olean")
            self.assertIn(tag, subprocess.check_output([sys.executable, str(PUBLISH_PATH), "--root", str(root), "--repo", "o/r", "--dry-run"], text=True))
            _write_exec(bin_dir / "gh", f"#!{sys.executable}\nimport json, sys\na=sys.argv[1:]\n"
                        f"open({str(log)!r},'a').write(json.dumps(a)+'\\n')\nsys.exit(1 if a[:2]==['release','view'] else 0)\n")
            subprocess.run([sys.executable, str(PUBLISH_PATH), "--root", str(root), "--repo", "o/r"], env=env, check=True, capture_output=True)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual((calls[0], calls[1][:3]), (["release", "view", tag, "--repo", "o/r"], ["release", "create", tag]))
            self.assertTrue("--prerelease" in calls[1] and calls[1][4].endswith("seed-meta.json"))


if __name__ == "__main__":
    unittest.main()
