#!/usr/bin/env python3
"""Pack and publish a `.lake/build` GitHub Release cache seed (or update its metadata)."""

import argparse
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

DEFAULT_REPO = "liubaiying101/extended-riemann-hypothesis-totally-real-CM"
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
TAG_PREFIX, META_ASSET, PART_SIZE = "ci-cache-seed-", "seed-meta.json", "1900m"
SHA256_RE = re.compile(r"[0-9a-fA-F]{64}")


def resolve_commit(root: Path, ref: str) -> str:
    return subprocess.check_output(["git", "-C", str(root), "rev-parse", "--verify", f"{ref}^{{commit}}"], text=True).strip()


def compute_pins_hash(root: Path, commit: str) -> str:
    h = hashlib.sha256()
    for rel in PIN_FILES:
        data = subprocess.check_output(["git", "-C", str(root), "show", f"{commit}:{rel}"])
        h.update(f"{rel}\0{len(data)}\0".encode() + data)
    return h.hexdigest()


def sha256_file(path: Path) -> str:
    with path.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()


def release_exists(repo: str, tag: str) -> bool:
    return subprocess.run(["gh", "release", "view", tag, "--repo", repo],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def pack_build_dir(root: Path, out_dir: Path, tag: str, part_size: str = PART_SIZE) -> list[Path]:
    prefix = str(out_dir / f"{tag}.tar.zst.part")
    subprocess.run(
        ["bash", "-o", "pipefail", "-c",
         'tar --exclude="*.setup.json" -cf - .lake/build | zstd -T0 -3 | split -b "$1" -d -a 2 - "$2"',
         "_", part_size, prefix],
        cwd=root, check=True,
    )
    parts = sorted(out_dir.glob(f"{tag}.tar.zst.part*"))
    if not parts:
        raise RuntimeError("pack pipeline produced no archive parts")
    return parts


def update_meta_only(root: Path, repo: str, tag: str, commit: str, dry_run: bool) -> None:
    pins_hash = compute_pins_hash(root, commit)
    out = subprocess.check_output(["gh", "release", "view", tag, "--repo", repo, "--json", "assets"], text=True)
    by_name = {a["name"]: a for a in json.loads(out).get("assets", [])
               if isinstance(a, dict) and isinstance(a.get("name"), str) and fnmatch.fnmatchcase(a["name"], "*.tar.zst.part*")}
    parts = sorted(by_name)
    if not parts:
        raise RuntimeError("no *.tar.zst.part* assets found in release")
    parts_sha256: dict[str, str] = {}
    for name in parts:
        d = by_name[name].get("digest")
        val = d.removeprefix("sha256:").strip().lower() if isinstance(d, str) and d.startswith("sha256:") else ""
        if not SHA256_RE.fullmatch(val):
            raise RuntimeError(f"asset {name!r} is missing a valid sha256: digest")
        parts_sha256[name] = val
    payload = json.dumps({"commit": commit, "pins_hash": pins_hash, "parts": parts, "parts_sha256": parts_sha256}, indent=2) + "\n"
    if dry_run:
        print(f"[dry-run] would upload {META_ASSET} to {repo} release {tag}:\n{payload}", end="")
        return
    with tempfile.TemporaryDirectory(prefix="publish-seed-meta-") as tmp:
        meta_path = Path(tmp) / META_ASSET
        meta_path.write_text(payload, encoding="utf-8")
        subprocess.run(["gh", "release", "upload", tag, str(meta_path), "--clobber", "--repo", repo], check=True)
    print(f"Updated {META_ASSET} on {repo} release {tag} ({len(parts)} part(s)).")


def publish_build(root: Path, repo: str, commit: str, dry_run: bool) -> None:
    tag = f"{TAG_PREFIX}{commit[:12]}"
    if not dry_run and release_exists(repo, tag):
        print(f"Release {tag} already exists; skipping (delete it first to republish).")
        return
    build_dir = root / ".lake" / "build"
    if not build_dir.is_dir():
        raise RuntimeError(f"build directory not found: {build_dir}")
    pins_hash = compute_pins_hash(root, commit)
    if dry_run:
        print(f"[dry-run] would publish {tag} to {repo} for commit {commit} (pins_hash={pins_hash}) from {build_dir}")
        return
    with tempfile.TemporaryDirectory(prefix="publish-seed-") as tmp:
        print(f"Packing {build_dir} for {tag}...")
        parts = pack_build_dir(root, Path(tmp), tag)
        meta = {"commit": commit, "pins_hash": pins_hash, "parts": [p.name for p in parts],
                "parts_sha256": {p.name: sha256_file(p) for p in parts}}
        meta_path = Path(tmp) / META_ASSET
        meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        notes = f"Prebuilt `.lake/build` cache seed for commit `{commit}` (`pins_hash`: `{pins_hash}`)."
        subprocess.run(["gh", "release", "create", tag, *(str(p) for p in parts), str(meta_path),
                        "--prerelease", "--target", commit, "--title", f"CI build cache seed ({commit[:12]})",
                        "--notes", notes, "--repo", repo], check=True)
    print(f"Published seed release {tag} to {repo}.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", help="GitHub owner/repo (default: $SEED_REPO, $GITHUB_REPOSITORY, or upstream)")
    parser.add_argument("--root", type=Path, default=Path("."), help="Repository root directory")
    parser.add_argument("--commit", help="Commit SHA to publish or tag metadata for (default: tag suffix or HEAD)")
    parser.add_argument("--update-meta-only", metavar="TAG", help="Only generate and upload seed-meta.json for TAG")
    parser.add_argument("--dry-run", action="store_true", help="Print planned action without modifying releases")
    args = parser.parse_args(argv)
    tag = args.update_meta_only
    if not args.commit and tag and (not tag.startswith(TAG_PREFIX) or len(tag) != len(TAG_PREFIX) + 12):
        parser.error(f"--commit is required when TAG does not match {TAG_PREFIX}<12-char-sha>")
    ref = args.commit or (tag[len(TAG_PREFIX):] if tag else "HEAD")
    root = args.root.resolve()
    repo = args.repo or os.environ.get("SEED_REPO") or os.environ.get("GITHUB_REPOSITORY") or DEFAULT_REPO
    try:
        commit = resolve_commit(root, ref)
        if tag:
            update_meta_only(root, repo, tag, commit, args.dry_run)
        else:
            publish_build(root, repo, commit, args.dry_run)
        return 0
    except (RuntimeError, OSError, subprocess.CalledProcessError, json.JSONDecodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
