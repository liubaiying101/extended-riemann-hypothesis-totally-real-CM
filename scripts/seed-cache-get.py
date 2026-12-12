#!/usr/bin/env python3
"""Discover, verify, and unpack a compatible GitHub Release `.lake/build` seed."""

import argparse
import contextlib
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from urllib import error as urlerr, parse as urlparse, request as urlreq

DEFAULT_REPO = "liubaiying101/extended-riemann-hypothesis-totally-real-CM"
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
TAG_PREFIX, META_ASSET = "ci-cache-seed-", "seed-meta.json"
API_BASE, DOWNLOAD_BASE, USER_AGENT = "https://api.github.com", "https://github.com", "erh-seed-cache/1"
MAX_RETRIES, CHUNK_SIZE, EXIT_NO_MATCH = 5, 1 << 20, 3
TRANSIENT_HTTP = frozenset({408, 429, 500, 502, 503, 504})
SHA256_RE = re.compile(r"[0-9a-fA-F]{64}")


def compute_pins_hash(root: Path) -> str:
    h = hashlib.sha256()
    for rel in PIN_FILES:
        data = (root / rel).read_bytes()
        h.update(f"{rel}\0{len(data)}\0".encode() + data)
    return h.hexdigest()


def _retry(fn, desc: str):
    for attempt in range(MAX_RETRIES + 1):
        try:
            return fn()
        except (urlerr.URLError, TimeoutError, http.client.HTTPException, ConnectionError) as exc:
            is_http = isinstance(exc, urlerr.HTTPError)
            if (is_http and exc.code not in TRANSIENT_HTTP) or attempt == MAX_RETRIES:
                raise
            err = f"HTTP {exc.code}" if is_http else str(exc)
            if is_http:
                exc.close()
            delay = min(2**attempt, 16)
            print(f"warning: {desc} failed ({err}); retrying in {delay}s ({attempt + 1}/{MAX_RETRIES})", file=sys.stderr)
            time.sleep(delay)


def _fetch_json(url: str, headers: dict[str, str], desc: str):
    def _once() -> bytes:
        with urlreq.urlopen(urlreq.Request(url, headers=headers), timeout=60) as resp:
            return resp.read()
    return json.loads(_retry(_once, desc).decode("utf-8"))


def _fetch_meta(url: str, tag: str, *, quiet_404: bool = False) -> dict | None:
    try:
        meta = _fetch_json(url, {"User-Agent": USER_AGENT}, f"fetch {tag}/{META_ASSET}")
    except urlerr.HTTPError as exc:
        if exc.code != 404:
            raise
        exc.close()
        if not quiet_404:
            print(f"warning: skipping {tag}: {META_ASSET} not found", file=sys.stderr)
        return None
    except ValueError as exc:
        print(f"warning: skipping {tag}: invalid {META_ASSET} ({exc})", file=sys.stderr)
        return None
    return meta if isinstance(meta, dict) else None


def download_file(url: str, dest: Path, expected_sha256: str, label: str) -> None:
    def _once() -> str:
        h = hashlib.sha256()
        with urlreq.urlopen(urlreq.Request(url, headers={"User-Agent": USER_AGENT}), timeout=60) as r, dest.open("wb") as f:
            while chunk := r.read(CHUNK_SIZE):
                f.write(chunk)
                h.update(chunk)
        return h.hexdigest()

    if (actual := _retry(_once, f"download {label}")) != expected_sha256.lower():
        raise RuntimeError(f"SHA-256 mismatch for {label}: expected {expected_sha256}, got {actual}")


def validate_parts(meta: dict, tag: str) -> list[tuple[str, str]]:
    parts, digests = meta.get("parts"), meta.get("parts_sha256")
    if not (isinstance(parts, list) and parts and all(isinstance(p, str) and p not in ("", ".", "..") and "/" not in p for p in parts)):
        raise RuntimeError(f"seed {tag} has invalid parts in {META_ASSET}")
    if not isinstance(digests, dict):
        raise RuntimeError(f"seed {tag} is missing parts_sha256 in {META_ASSET}")
    bad = [n for n in parts if not (isinstance(v := digests.get(n), str) and SHA256_RE.fullmatch(v))]
    if bad:
        raise RuntimeError(f"seed {tag} missing/invalid 64-hex SHA-256 for {bad[0]} in {META_ASSET}")
    return [(n, digests[n].lower()) for n in parts]


def resolve_exact_seed(repo: str, pins_hash: str, exact_commits: list[str]):
    for sha in exact_commits:
        tag = f"{TAG_PREFIX}{sha[:12]}"
        base = f"{DOWNLOAD_BASE}/{repo}/releases/download/{tag}"
        meta = _fetch_meta(f"{base}/{META_ASSET}", tag, quiet_404=True)
        commit = meta.get("commit") if meta and meta.get("pins_hash") == pins_hash else None
        if isinstance(commit, str) and commit.strip().lower() == sha:
            return tag, sha, [(n, f"{base}/{urlparse.quote(n, safe='')}", d) for n, d in validate_parts(meta, tag)], "exact"
    return None


def resolve_fallback_seed(repo: str, token: str | None, pins_hash: str, exact_commits: list[str], ancestors: list[str]):
    headers = {"User-Agent": USER_AGENT, "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    page = _fetch_json(f"{API_BASE}/repos/{repo}/releases?per_page=100", headers, "list releases")
    if not isinstance(page, list):
        raise RuntimeError("unexpected GitHub releases response")
    exact_rank = {sha[:12]: i for i, sha in reversed(list(enumerate(exact_commits)))}
    anc_rank = {sha.lower()[:12]: i for i, sha in reversed(list(enumerate(ancestors)))}
    exact_set, candidates = set(exact_commits), []
    for idx, rel in enumerate(page):
        tag = rel.get("tag_name") if isinstance(rel, dict) and not rel.get("draft") else None
        if not (isinstance(tag, str) and tag.startswith(TAG_PREFIX) and isinstance(rel.get("assets"), list)):
            continue
        assets = {a["name"]: a["browser_download_url"] for a in rel["assets"]
                  if isinstance(a, dict) and isinstance(a.get("name"), str) and isinstance(u := a.get("browser_download_url"), str) and u}
        if META_ASSET not in assets:
            continue
        p = tag[len(TAG_PREFIX):].lower()
        key = (0, exact_rank[p], "exact") if p in exact_rank else (1, anc_rank[p], "ancestor") if p in anc_rank else (2, idx, "newest")
        candidates.append((key, tag, assets))
    candidates.sort(key=lambda c: c[0][:2])
    for (_, _, reason), tag, assets in candidates:
        meta = _fetch_meta(assets[META_ASSET], tag)
        if not meta or meta.get("pins_hash") != pins_hash or not isinstance(meta.get("commit"), str):
            continue
        commit = meta["commit"].strip().lower()
        if reason == "exact" and commit not in exact_set:
            continue
        raw_parts = meta.get("parts")
        if not (isinstance(raw_parts, list) and raw_parts and all(isinstance(p, str) and p in assets for p in raw_parts)):
            print(f"warning: skipping {tag}: incomplete part assets", file=sys.stderr)
            continue
        return tag, commit, [(n, assets[n], d) for n, d in validate_parts(meta, tag)], reason
    return None


def _git_lines(root: Path, *args: str) -> list[str]:
    res = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)
    return [s.strip() for s in res.stdout.splitlines() if s.strip()] if res.returncode == 0 else []


def unpack_parts(part_paths: list[Path], root: Path) -> None:
    with subprocess.Popen(["tar", "--zstd", "-xf", "-", ".lake/build"], stdin=subprocess.PIPE, cwd=root) as proc:
        assert proc.stdin is not None
        with contextlib.suppress(BrokenPipeError), proc.stdin:
            for path in part_paths:
                with path.open("rb") as fh:
                    while chunk := fh.read(CHUNK_SIZE):
                        proc.stdin.write(chunk)
    if proc.returncode != 0:
        raise RuntimeError(f"tar --zstd -xf - .lake/build failed (exit {proc.returncode}); remove partial .lake/build before retrying")


def write_github_output(path: str | None, seeded: bool) -> None:
    if path:
        with open(path, "a", encoding="utf-8") as f:
            f.write(f"seeded={'true' if seeded else 'false'}\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", help="GitHub owner/repo (default: $SEED_REPO or upstream)")
    parser.add_argument("--root", type=Path, default=Path("."), help="Repository root directory")
    parser.add_argument("--exact-only", action="store_true", help="Only match HEAD or --extra-commit via direct URL")
    parser.add_argument("--extra-commit", action="append", default=[], help="Extra exact-match commit SHA (repeatable)")
    parser.add_argument("--force", action="store_true", help="Overwrite an existing .lake/build")
    parser.add_argument("--dry-run", action="store_true", help="Resolve and print selected seed without downloading")
    parser.add_argument("--print-pins-hash", action="store_true", help="Print SHA-256 hash of pin files and exit")
    parser.add_argument("--github-output", help="Path to $GITHUB_OUTPUT file")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        pins_hash = compute_pins_hash(root)
        if args.print_pins_hash:
            print(pins_hash)
            return 0
        if not args.force and (root / ".lake/build/lib/lean/Main.olean").exists():
            print(".lake/build already present; pass --force to overwrite.")
            write_github_output(args.github_output, False)
            return 0
        repo = args.repo or os.environ.get("SEED_REPO") or DEFAULT_REPO
        head_sha = (_git_lines(root, "rev-parse", "HEAD") or [None])[0]
        exact = list(dict.fromkeys(s for r in (head_sha, *args.extra_commit) if (s := (r or "").strip().lower())))
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or None
        selected = (resolve_exact_seed(repo, pins_hash, exact) if args.exact_only
                    else resolve_fallback_seed(repo, token, pins_hash, exact, _git_lines(root, "rev-list", "--max-count=200", "HEAD")))
        if selected is None:
            print(f"No compatible {'exact ' if args.exact_only else ''}seed release found in {repo} for pins_hash {pins_hash[:12]}.", file=sys.stderr)
            write_github_output(args.github_output, False)
            return EXIT_NO_MATCH
        tag, commit, parts, reason = selected
        print(f"Selected seed {tag} ({reason} match, commit {commit[:12]}, {len(parts)} part(s)).")
        if args.dry_run:
            return 0
        with tempfile.TemporaryDirectory(prefix="seed-cache-") as tmp:
            part_paths = [Path(tmp) / f"part-{i:04d}" for i in range(len(parts))]
            for dest, (name, url, digest) in zip(part_paths, parts):
                print(f"Downloading {name}...")
                download_file(url, dest, digest, name)
            print(f"Unpacking {len(part_paths)} part(s) into {root}...")
            unpack_parts(part_paths, root)
        write_github_output(args.github_output, True)
        return 0
    except (RuntimeError, ValueError, OSError, urlerr.URLError, http.client.HTTPException) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
