#!/usr/bin/env python3
"""Unit and end-to-end tests for `scripts/leanchecker-sweep.py` (stdlib only)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import os
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
SWEEP_PATH = REPO_ROOT / "scripts" / "leanchecker-sweep.py"
ALLOWLIST_PATH = REPO_ROOT / "data" / "leanchecker_allowlist.txt"


def _load_sweep_module():
    spec = importlib.util.spec_from_file_location("leanchecker_sweep", SWEEP_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["leanchecker_sweep"] = mod
    spec.loader.exec_module(mod)
    return mod


sweep = _load_sweep_module()


def _touch_olean_bundle(
    olean_root: Path,
    module: str,
    *,
    olean: bytes = b"olean",
    private: bytes | None = b"private",
    server: bytes | None = b"server",
) -> dict[str, Path]:
    rel = Path(*module.split("."))
    base = olean_root / rel
    base.parent.mkdir(parents=True, exist_ok=True)
    paths: dict[str, Path] = {}
    p_main = olean_root / f"{rel}.olean"
    p_main.write_bytes(olean)
    paths[".olean"] = p_main
    if private is not None:
        p_priv = olean_root / f"{rel}.olean.private"
        p_priv.write_bytes(private)
        paths[".olean.private"] = p_priv
    if server is not None:
        p_srv = olean_root / f"{rel}.olean.server"
        p_srv.write_bytes(server)
        paths[".olean.server"] = p_srv
    return paths


def _touch_src(src_root: Path, module: str) -> Path:
    rel = Path(*module.split("."))
    path = (src_root / rel).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"-- {module}\n", encoding="utf-8")
    return path


def _write_mock_leanchecker(
    directory: Path,
    *,
    failing_modules: set[str] = frozenset(),
    log_file: Path | None = None,
) -> Path:
    script = directory / "mock_leanchecker.py"
    fail_repr = repr(sorted(failing_modules))
    log_repr = repr(str(log_file)) if log_file is not None else "None"
    script.write_text(
        f"""#!{sys.executable}
import sys
from pathlib import Path

mod = sys.argv[1]
log_path = {log_repr}
if log_path is not None:
    with open(log_path, "a", encoding="utf-8") as fh:
        fh.write(mod + "\\n")
failing = set({fail_repr})
if mod in failing:
    print(f"kernel failed: type mismatch in {{mod}}", file=sys.stderr)
    sys.exit(1)
sys.exit(0)
""",
        encoding="utf-8",
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return script


class TestContentHashing(unittest.TestCase):
    def test_hashes_all_three_artifacts_and_detects_private_byte_change(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            olean_root = Path(tmp) / ".lake" / "build" / "lib" / "lean"
            paths = _touch_olean_bundle(
                olean_root,
                "Lib.Foo.Bar",
                olean=b"ABCD",
                private=b"1234",
                server=b"WXYZ",
            )
            sha1, arts1 = sweep.compute_module_sha256(olean_root, "Lib.Foo.Bar")
            self.assertEqual(
                arts1,
                (
                    "Lib/Foo/Bar.olean",
                    "Lib/Foo/Bar.olean.private",
                    "Lib/Foo/Bar.olean.server",
                ),
            )

            # Flip 1 byte in .olean.private while keeping length identical.
            paths[".olean.private"].write_bytes(b"1235")
            sha2, _ = sweep.compute_module_sha256(olean_root, "Lib.Foo.Bar")
            self.assertNotEqual(sha1, sha2)

            # Flip 1 byte in .olean.server as well.
            paths[".olean.server"].write_bytes(b"WXY0")
            sha3, _ = sweep.compute_module_sha256(olean_root, "Lib.Foo.Bar")
            self.assertNotEqual(sha2, sha3)

    def test_missing_artifacts_raises(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            olean_root = Path(tmp) / "olean"
            olean_root.mkdir()
            with self.assertRaises(FileNotFoundError):
                sweep.compute_module_sha256(olean_root, "Lib.Missing")


class TestModuleDiscoveryAndPartitioning(unittest.TestCase):
    def test_discover_changed_modules_excludes_challenge_and_detects_private_mtime(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            olean_root = root / "olean"
            marker = root / "build-start"

            old_paths = _touch_olean_bundle(olean_root, "Lib.OldUnchanged")
            priv_only_paths = _touch_olean_bundle(olean_root, "Lib.PrivateUpdated")
            chal_paths = _touch_olean_bundle(olean_root, "Challenge")
            chal_sub_paths = _touch_olean_bundle(olean_root, "Challenge.Helper")
            other_paths = _touch_olean_bundle(olean_root, "Mathlib.SomeLemma")
            new_paths = _touch_olean_bundle(olean_root, "New.Fresh")

            old_ns = 1_700_000_000_000_000_000
            marker_ns = 1_700_000_010_000_000_000
            new_ns = 1_700_000_020_000_000_000

            marker.write_text("", encoding="utf-8")
            os.utime(marker, ns=(marker_ns, marker_ns))

            for group in (old_paths, priv_only_paths, chal_paths, chal_sub_paths, other_paths):
                for p in group.values():
                    os.utime(p, ns=(old_ns, old_ns))

            # Update ONLY .olean.private mtime on Lib.PrivateUpdated.
            os.utime(priv_only_paths[".olean.private"], ns=(new_ns, new_ns))
            # Update Challenge*, Mathlib.*, and New.Fresh newer than marker.
            for group in (chal_paths, chal_sub_paths, other_paths, new_paths):
                for p in group.values():
                    os.utime(p, ns=(new_ns, new_ns))

            changed = sweep.discover_changed_modules(
                olean_root, marker, sweep.DEFAULT_ROOTS
            )
            self.assertEqual(changed, ["Lib.PrivateUpdated", "New.Fresh"])

    def test_partition_prefix_parents_isolates_phase2_solo(self) -> None:
        universe = [
            "Lib.Analytic.AramataBrauer",
            "Lib.Analytic.AramataBrauer.Foo",
            "Lib.Other.Leaf",
            "Main",
        ]
        phase1, phase2 = sweep.partition_prefix_parents(universe, universe=universe)
        self.assertEqual(
            phase1,
            ["Lib.Analytic.AramataBrauer.Foo", "Lib.Other.Leaf", "Main"],
        )
        self.assertEqual(phase2, ["Lib.Analytic.AramataBrauer"])

        # Even when only the parent changed, passing universe still isolates it.
        p1_changed, p2_changed = sweep.partition_prefix_parents(
            ["Lib.Analytic.AramataBrauer", "Lib.Other.Leaf"],
            universe=universe,
        )
        self.assertEqual(p1_changed, ["Lib.Other.Leaf"])
        self.assertEqual(p2_changed, ["Lib.Analytic.AramataBrauer"])


class TestClassificationAndAllowlist(unittest.TestCase):
    def test_classify_result_checks_error_before_reject(self) -> None:
        # Both OS error ("Too many open files") and REJECT ("uncaught exception") present:
        # ERROR MUST win.
        status, _ = sweep.classify_result(
            1,
            "uncaught exception: Too many open files while reading foo.olean",
            timed_out=False,
            memcapped=False,
        )
        self.assertEqual(status, sweep.STATUS_ERROR)

        for token in ("ENFILE", "ENOENT"):
            status, _ = sweep.classify_result(
                1,
                f"kernel failed: {token} opening archive",
                timed_out=False,
                memcapped=False,
            )
            self.assertEqual(status, sweep.STATUS_ERROR)

        status, _ = sweep.classify_result(
            1,
            "maximum recursion depth reached",
            timed_out=False,
            memcapped=False,
        )
        self.assertEqual(status, sweep.STATUS_DEEP_REC)

        status, _ = sweep.classify_result(
            1,
            "type mismatch at declaration foo",
            timed_out=False,
            memcapped=False,
        )
        self.assertEqual(status, sweep.STATUS_REJECT)

        status, _ = sweep.classify_result(
            -9, "", timed_out=True, memcapped=False
        )
        self.assertEqual(status, sweep.STATUS_TIMEOUT)

        status, _ = sweep.classify_result(
            -9, "", timed_out=False, memcapped=True
        )
        self.assertEqual(status, sweep.STATUS_MEMCAP)

        status, _ = sweep.classify_result(
            0, "", timed_out=False, memcapped=False
        )
        self.assertEqual(status, sweep.STATUS_PASS)

    def test_load_allowlist_strips_comments_and_blank_lines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "allowlist.txt"
            path.write_text(
                "\n"
                "# Full-line comment\n"
                "   # Indented comment\n"
                "Lib.Foo.Bar  # inline comment | TIMEOUT\n"
                "  Lib.Baz.Qux\t# tab + inline comment\n"
                "\n",
                encoding="utf-8",
            )
            loaded = sweep.load_allowlist(path)
            self.assertEqual(loaded, {"Lib.Foo.Bar", "Lib.Baz.Qux"})

    def test_repo_allowlist_shrink_only_lib_modules(self) -> None:
        entries = sweep.load_allowlist(ALLOWLIST_PATH)
        self.assertLessEqual(len(entries), 32)
        self.assertTrue(all(m.startswith("Lib.") for m in entries))


class TestRunnerAndCLI(unittest.TestCase):
    def test_default_poll_interval_is_0_2(self) -> None:
        args = sweep.parse_args(["--all"])
        self.assertAlmostEqual(args.poll_interval, 0.2)

    def test_build_runner_command_prepends_lc_parent_to_path(self) -> None:
        with mock.patch.object(
            sweep.subprocess,
            "check_output",
            side_effect=[
                "/some/lean/path",
                "/opt/elan/toolchains/lean4/bin/leanchecker\n",
            ],
        ):
            cmd, env = sweep.build_runner_command(leanchecker_bin=None, use_lake_env=False)
        self.assertEqual(cmd, ["/opt/elan/toolchains/lean4/bin/leanchecker"])
        self.assertEqual(env["LEAN_PATH"], "/some/lean/path")
        self.assertEqual(
            env["PATH"].split(os.pathsep)[0],
            "/opt/elan/toolchains/lean4/bin",
        )

    def _run_main(self, argv: list[str]) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = sweep.main(argv)
        return rc, out.getvalue(), err.getvalue()

    def test_end_to_end_shrink_only_and_ledger_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src_root = root / "src"
            olean_root = root / "olean"
            ledger_path = root / "data" / "leanchecker_ledger.jsonl"
            allowlist_path = root / "allowlist.txt"
            log_file = root / "invocations.log"

            modules = ["Lib.Good", "Lib.AllowFail", "Lib.BadNew"]
            for m in modules:
                _touch_src(src_root, m)
                _touch_olean_bundle(olean_root, m)

            # (a) Non-allowlisted failure -> exit code 1.
            allowlist_path.write_text("Lib.AllowFail  # expected fail\n", encoding="utf-8")
            mock_bin = _write_mock_leanchecker(
                root, failing_modules={"Lib.AllowFail", "Lib.BadNew"}
            )
            rc, _, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 1)
            self.assertIn("Lib.BadNew", err)

            # (b) Allowlisted failure only -> exit code 0, atomic ledger written.
            mock_bin = _write_mock_leanchecker(
                root, failing_modules={"Lib.AllowFail"}, log_file=log_file
            )
            # Clear ledger so Lib.BadNew is re-checked as PASS.
            ledger_path.unlink()
            rc, _, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 0, err)
            self.assertTrue(ledger_path.is_file())
            # No leftover temp files in ledger parent dir.
            leftovers = [p for p in ledger_path.parent.iterdir() if p.name.startswith(".leanchecker_ledger_")]
            self.assertEqual(leftovers, [])
            first_run_calls = log_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(set(first_run_calls), {"Lib.Good", "Lib.AllowFail", "Lib.BadNew"})

            # (d) Second --all run skips cached PASS modules (Lib.Good, Lib.BadNew)
            # and only invokes Lib.AllowFail.
            log_file.write_text("", encoding="utf-8")
            rc, out, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 0, err)
            self.assertIn("cached_pass=2", out)
            second_run_calls = log_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(second_run_calls, ["Lib.AllowFail"])

            # (c1) Stale allowlist: allowlisted module now PASSes -> exit code 1.
            mock_bin_all_pass = _write_mock_leanchecker(root, failing_modules=set())
            rc, _, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin_all_pass),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 1)
            self.assertIn("Lib.AllowFail", err)

            # On a subsequent --all run with empty to_check, stale entry (cached PASS) still exits 1.
            rc, _, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin_all_pass),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 1)
            self.assertIn("Lib.AllowFail", err)

            # (c2) Stale allowlist: allowlisted module removed from src/ -> exit code 1.
            allowlist_path.write_text("Lib.RemovedModule\n", encoding="utf-8")
            rc, _, err = self._run_main([
                "--all",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--allowlist", str(allowlist_path),
                "--leanchecker-bin", str(mock_bin_all_pass),
                "--jobs", "2",
            ])
            self.assertEqual(rc, 1)
            self.assertIn("Lib.RemovedModule", err)

    def test_modules_selector_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src_root = root / "src"
            olean_root = root / "olean"
            ledger_path = root / "ledger.jsonl"

            _touch_src(src_root, "Main")
            _touch_src(src_root, "Lib.Other")
            _touch_olean_bundle(olean_root, "Main")
            _touch_olean_bundle(olean_root, "Lib.Other")
            mock_bin = _write_mock_leanchecker(root, failing_modules={"Lib.Other"})

            rc, out, err = self._run_main([
                "--modules", "Main",
                "--src-root", str(src_root),
                "--olean-root", str(olean_root),
                "--ledger", str(ledger_path),
                "--leanchecker-bin", str(mock_bin),
            ])
            self.assertEqual(rc, 0, err)
            self.assertIn("[modules (1)]", out)
            loaded = sweep.load_ledger(ledger_path)
            self.assertEqual(len(loaded), 1)
            only_rec = next(iter(loaded.values()))
            self.assertEqual(only_rec.module, "Main")
            self.assertEqual(only_rec.status, sweep.STATUS_PASS)


if __name__ == "__main__":
    unittest.main()
