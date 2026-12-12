#!/usr/bin/env python3
"""Content-addressed leanchecker sweep with file-budget gating, prefix-parent
isolation, /proc RSS polling, and shrink-only allowlist enforcement.

Modes:
  --changed-since <marker-file>   CI mode: check project .olean artifacts newer
                                  than <marker-file> (excludes Challenge).
  --all                           Milestone mode: check every project module
                                  under --src-root whose combined content hash
                                  is not already PASS in the ledger.
  --modules <MODULE ...>          Explicit mode: check specific module(s)
                                  through the same harness, memcap, and ledger.

No third-party dependencies (Python 3 stdlib only).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Project module roots to inspect (excludes Challenge and external deps).
DEFAULT_ROOTS: Tuple[str, ...] = ("Lib", "New", "Statements", "Main")
EXCLUDED_PREFIXES: Tuple[str, ...] = ("Challenge",)
OLEAN_SUFFIXES: Tuple[str, ...] = (".olean", ".olean.private", ".olean.server")

# Status taxonomy.
STATUS_PASS = "PASS"
STATUS_REJECT = "REJECT"
STATUS_DEEP_REC = "DEEP_REC"
STATUS_TIMEOUT = "TIMEOUT"
STATUS_MEMCAP = "MEMCAP"
STATUS_ERROR = "ERROR"

# OS/IO error patterns checked BEFORE REJECT.
ERROR_PATTERNS: Tuple[re.Pattern[str], ...] = (
    re.compile(r"Too many open files", re.IGNORECASE),
    re.compile(r"\b(?:ENFILE|EMFILE|ENOENT|EACCES|EIO|ENOSPC)\b"),
    re.compile(r"No such file or directory", re.IGNORECASE),
    re.compile(r"Permission denied", re.IGNORECASE),
    re.compile(r"failed to read file", re.IGNORECASE),
    re.compile(r"could not open file", re.IGNORECASE),
    re.compile(r"cannot allocate memory", re.IGNORECASE),
    re.compile(r"Killed\b"),
)

DEEP_REC_PATTERNS: Tuple[re.Pattern[str], ...] = (
    re.compile(r"maximum recursion depth", re.IGNORECASE),
    re.compile(r"deep recursion", re.IGNORECASE),
    re.compile(r"stack overflow", re.IGNORECASE),
)

REJECT_PATTERNS: Tuple[re.Pattern[str], ...] = (
    re.compile(r"uncaught exception", re.IGNORECASE),
    re.compile(r"type mismatch", re.IGNORECASE),
    re.compile(r"kernel failed", re.IGNORECASE),
    re.compile(r"declaration .* has a different", re.IGNORECASE),
    re.compile(r"unknown constant", re.IGNORECASE),
    re.compile(r"invalid .* environment", re.IGNORECASE),
    re.compile(r"application type mismatch", re.IGNORECASE),
    re.compile(r"failed to verify", re.IGNORECASE),
)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------

@dataclass
class LedgerRecord:
    module: str
    olean_sha256: str
    status: str
    elapsed_s: float
    max_vm_rss_mb: float
    max_rss_anon_mb: float
    returncode: Optional[int]
    timestamp: str
    detail: str = ""
    artifacts: Tuple[str, ...] = ()

    @property
    def key(self) -> Tuple[str, str]:
        return (self.module, self.olean_sha256)


# ---------------------------------------------------------------------------
# Content hashing (Spike S8: .olean + .olean.private + .olean.server)
# ---------------------------------------------------------------------------

def module_to_rel_base(module: str) -> Path:
    return Path(*module.split("."))


def existing_artifacts(olean_root: Path, module: str) -> List[Path]:
    rel = module_to_rel_base(module)
    found: List[Path] = []
    for suffix in OLEAN_SUFFIXES:
        p = olean_root / f"{rel}{suffix}"
        if p.is_file():
            found.append(p)
    return found


def compute_module_sha256(olean_root: Path, module: str) -> Tuple[str, Tuple[str, ...]]:
    """Compute a combined SHA-256 over .olean, .olean.private, and .olean.server.

    Length-prefixes each filename and file byte length so distinct artifact
    layouts cannot collide.
    """
    artifacts = existing_artifacts(olean_root, module)
    if not artifacts:
        raise FileNotFoundError(f"No .olean artifacts found for {module} under {olean_root}")

    h = hashlib.sha256()
    names: List[str] = []
    for path in artifacts:
        rel_name = path.relative_to(olean_root).as_posix()
        names.append(rel_name)
        size = path.stat().st_size
        h.update(f"{rel_name}\0{size}\0".encode("utf-8"))
        with path.open("rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
    return h.hexdigest(), tuple(names)


# ---------------------------------------------------------------------------
# Module discovery & prefix-parent isolation
# ---------------------------------------------------------------------------

def is_excluded(module: str) -> bool:
    return any(module == p or module.startswith(p + ".") for p in EXCLUDED_PREFIXES)


def is_in_roots(module: str, roots: Sequence[str]) -> bool:
    return any(module == r or module.startswith(r + ".") for r in roots)


def discover_all_modules(src_root: Path, roots: Sequence[str]) -> List[str]:
    """Discover all Lean modules under src_root matching allowed roots."""
    modules: Set[str] = set()
    if not src_root.is_dir():
        raise FileNotFoundError(f"Source root does not exist: {src_root}")
    for path in src_root.rglob("*.lean"):
        rel = path.relative_to(src_root).with_suffix("")
        mod = ".".join(rel.parts)
        if not mod or is_excluded(mod) or not is_in_roots(mod, roots):
            continue
        modules.add(mod)
    return sorted(modules)


def discover_changed_modules(
    olean_root: Path,
    marker_file: Path,
    roots: Sequence[str],
) -> List[str]:
    """Find project modules with any .olean* artifact newer than marker_file."""
    if not marker_file.exists():
        raise FileNotFoundError(f"Marker file does not exist: {marker_file}")
    if not olean_root.is_dir():
        raise FileNotFoundError(f"olean root does not exist: {olean_root}")

    cutoff = marker_file.stat().st_mtime_ns
    changed: Set[str] = set()

    for suffix in OLEAN_SUFFIXES:
        for path in olean_root.rglob(f"*{suffix}"):
            try:
                if path.stat().st_mtime_ns <= cutoff:
                    continue
            except FileNotFoundError:
                continue
            rel_str = path.relative_to(olean_root).as_posix()
            if not rel_str.endswith(suffix):
                continue
            base = rel_str[: -len(suffix)]
            mod = base.replace("/", ".")
            if not mod or is_excluded(mod) or not is_in_roots(mod, roots):
                continue
            changed.add(mod)

    return sorted(changed)


def partition_prefix_parents(
    modules: Sequence[str],
    universe: Optional[Sequence[str]] = None,
) -> Tuple[List[str], List[str]]:
    """Dynamically isolate any module M that is a dot-prefix of some M.* module.

    If `universe` is provided (e.g. all modules under src/), prefix detection
    considers the full repository module graph so a changed parent is still
    isolated even if none of its children changed in the same run.
    """
    ref = set(universe) if universe is not None else set(modules)
    all_prefixes: Set[str] = set()
    for mod in ref:
        parts = mod.split(".")
        for i in range(1, len(parts)):
            all_prefixes.add(".".join(parts[:i]))

    phase1_parallel: List[str] = []
    phase2_solo: List[str] = []
    for mod in modules:
        if mod in all_prefixes:
            phase2_solo.append(mod)
        else:
            phase1_parallel.append(mod)
    return phase1_parallel, phase2_solo


# ---------------------------------------------------------------------------
# Open-file budget gate (Linux /proc/sys/fs/file-{nr,max}, graceful elsewhere)
# ---------------------------------------------------------------------------

class FileBudgetGate:
    """Prevents ENFILE during parallel local sweeps by gating admissions against
    the live Linux system open-file table (/proc/sys/fs/file-nr & file-max).

    On macOS or environments without procfs, all operations are safe no-ops.
    """

    FILE_NR = Path("/proc/sys/fs/file-nr")
    FILE_MAX = Path("/proc/sys/fs/file-max")

    def __init__(
        self,
        reserve_ratio: float = 0.60,
        live_cap_ratio: float = 0.55,
        default_estimate: int = 100_000,
    ) -> None:
        self.reserve_ratio = reserve_ratio
        self.live_cap_ratio = live_cap_ratio
        self.default_estimate = default_estimate
        self._lock = threading.Lock()
        self._cond = threading.Condition(self._lock)
        self._reserved = 0
        self._enabled = self.FILE_NR.is_file() and self.FILE_MAX.is_file()

    def _read_proc(self) -> Optional[Tuple[int, int]]:
        if not self._enabled:
            return None
        try:
            file_nr_parts = self.FILE_NR.read_text(encoding="utf-8").split()
            allocated = int(file_nr_parts[0])
            file_max = int(self.FILE_MAX.read_text(encoding="utf-8").strip())
            if file_max <= 0:
                return None
            return allocated, file_max
        except (OSError, ValueError, IndexError):
            return None

    def estimate_fds(self, env_module_count: Optional[int] = None) -> int:
        if env_module_count and env_module_count > 0:
            # Empirically calibrated ~9.0x open fds per transitive module.
            return max(1_000, int(env_module_count * 9.0))
        return self.default_estimate

    def acquire(self, est_fds: int, poll_s: float = 0.5, max_wait_s: float = 600.0) -> int:
        if not self._enabled:
            return 0
        deadline = time.monotonic() + max_wait_s
        with self._cond:
            while True:
                stats = self._read_proc()
                if stats is None:
                    return 0
                allocated, file_max = stats
                live_cap = int(file_max * self.live_cap_ratio)
                reserve_cap = int(file_max * self.reserve_ratio)

                # Never deadlock when nothing else is in flight.
                if self._reserved == 0:
                    self._reserved += est_fds
                    return est_fds
                if allocated + est_fds <= live_cap and self._reserved + est_fds <= reserve_cap:
                    self._reserved += est_fds
                    return est_fds
                if time.monotonic() >= deadline:
                    # Proceed with caution rather than hanging indefinitely.
                    self._reserved += est_fds
                    return est_fds
                self._cond.wait(timeout=poll_s)

    def release(self, est_fds: int) -> None:
        if not self._enabled or est_fds <= 0:
            return
        with self._cond:
            self._reserved = max(0, self._reserved - est_fds)
            self._cond.notify_all()


# ---------------------------------------------------------------------------
# /proc/<pid>/status memory polling (NEVER ulimit -v / RLIMIT_AS!)
# ---------------------------------------------------------------------------

def read_proc_memory_mb(pid: int) -> Tuple[float, float]:
    """Return (VmRSS_MB, RssAnon_MB) for pid using /proc/<pid>/status.

    Returns (0.0, 0.0) on non-Linux hosts or if the process has exited.
    """
    status_path = Path(f"/proc/{pid}/status")
    vm_rss_kb = 0
    rss_anon_kb = 0
    try:
        text = status_path.read_text(encoding="utf-8")
    except OSError:
        return 0.0, 0.0
    for line in text.splitlines():
        if line.startswith("VmRSS:"):
            parts = line.split()
            if len(parts) >= 2 and parts[1].isdigit():
                vm_rss_kb = int(parts[1])
        elif line.startswith("RssAnon:"):
            parts = line.split()
            if len(parts) >= 2 and parts[1].isdigit():
                rss_anon_kb = int(parts[1])
    return vm_rss_kb / 1024.0, rss_anon_kb / 1024.0


# ---------------------------------------------------------------------------
# Failure classification (ERROR checked BEFORE REJECT)
# ---------------------------------------------------------------------------

def classify_result(
    returncode: Optional[int],
    output: str,
    timed_out: bool,
    memcapped: bool,
) -> Tuple[str, str]:
    """Classify a single leanchecker invocation."""
    if timed_out:
        return STATUS_TIMEOUT, "exceeded wall-clock timeout"
    if memcapped:
        return STATUS_MEMCAP, "exceeded VmRSS/RssAnon cap"
    if returncode == 0:
        return STATUS_PASS, ""

    # 1. OS / IO errors MUST be checked before REJECT.
    for pat in ERROR_PATTERNS:
        m = pat.search(output)
        if m:
            return STATUS_ERROR, f"matched OS/IO pattern: {m.group(0)}"

    # 2. Deep recursion / stack overflow.
    for pat in DEEP_REC_PATTERNS:
        m = pat.search(output)
        if m:
            return STATUS_DEEP_REC, f"matched recursion pattern: {m.group(0)}"

    # 3. Kernel rejection patterns.
    for pat in REJECT_PATTERNS:
        m = pat.search(output)
        if m:
            return STATUS_REJECT, f"matched reject pattern: {m.group(0)}"

    # 4. Fallback for signal kills or unrecognized non-zero exit.
    if returncode is not None and returncode < 0:
        return STATUS_ERROR, f"terminated by signal {-returncode}"
    return STATUS_REJECT, f"non-zero exit code {returncode}"


# ---------------------------------------------------------------------------
# Command resolution (lake env)
# ---------------------------------------------------------------------------

def build_runner_command(
    leanchecker_bin: Optional[str],
    use_lake_env: bool,
) -> Tuple[List[str], Dict[str, str]]:
    """Resolve leanchecker command prefix and environment.

    By default, resolves `leanchecker` and `LEAN_PATH` once via `lake env` to
    avoid spawning Lake per module during high-concurrency sweeps.
    """
    env = os.environ.copy()
    if leanchecker_bin:
        return [leanchecker_bin], env
    if use_lake_env:
        return ["lake", "env", "leanchecker"], env

    try:
        out = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if out:
            env["LEAN_PATH"] = out
        lc_path = subprocess.check_output(
            ["lake", "env", "sh", "-c", "command -v leanchecker"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if lc_path:
            lc_dir = str(Path(lc_path).parent)
            existing_path = env.get("PATH", "")
            env["PATH"] = f"{lc_dir}{os.pathsep}{existing_path}" if existing_path else lc_dir
            return [lc_path], env
    except (OSError, subprocess.CalledProcessError):
        pass

    which_lc = shutil.which("leanchecker")
    if which_lc and env.get("LEAN_PATH"):
        return [which_lc], env
    return ["lake", "env", "leanchecker"], env


# ---------------------------------------------------------------------------
# Single-module execution
# ---------------------------------------------------------------------------

def _kill_process_group(proc: subprocess.Popen[str]) -> None:
    try:
        os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        try:
            proc.kill()
        except OSError:
            pass


def check_one_module(
    module: str,
    olean_root: Path,
    cmd_prefix: Sequence[str],
    env: Dict[str, str],
    timeout_s: float,
    memcap_rss_mb: Optional[float],
    memcap_anon_mb: Optional[float],
    poll_s: float,
    gate: FileBudgetGate,
    est_fds: int,
) -> LedgerRecord:
    sha, artifacts = compute_module_sha256(olean_root, module)
    cmd = list(cmd_prefix) + [module]
    now_iso = dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")

    held = gate.acquire(est_fds)
    start = time.monotonic()
    max_rss = 0.0
    max_anon = 0.0
    timed_out = False
    memcapped = False
    output = ""
    returncode: Optional[int] = None

    try:
        proc = subprocess.Popen(
            cmd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            start_new_session=True,
        )
        while proc.poll() is None:
            elapsed = time.monotonic() - start
            if elapsed >= timeout_s:
                timed_out = True
                _kill_process_group(proc)
                break
            rss_mb, anon_mb = read_proc_memory_mb(proc.pid)
            if rss_mb > max_rss:
                max_rss = rss_mb
            if anon_mb > max_anon:
                max_anon = anon_mb
            if memcap_rss_mb is not None and rss_mb > memcap_rss_mb:
                memcapped = True
                _kill_process_group(proc)
                break
            if memcap_anon_mb is not None and anon_mb > memcap_anon_mb:
                memcapped = True
                _kill_process_group(proc)
                break
            time.sleep(poll_s)

        try:
            out, _ = proc.communicate(timeout=15.0)
            output = out or ""
        except subprocess.TimeoutExpired:
            _kill_process_group(proc)
            output = ""
        returncode = proc.returncode
    except OSError as exc:
        elapsed = time.monotonic() - start
        return LedgerRecord(
            module=module,
            olean_sha256=sha,
            status=STATUS_ERROR,
            elapsed_s=round(elapsed, 3),
            max_vm_rss_mb=round(max_rss, 1),
            max_rss_anon_mb=round(max_anon, 1),
            returncode=None,
            timestamp=now_iso,
            detail=f"spawn failed: {exc}",
            artifacts=artifacts,
        )
    finally:
        gate.release(held)

    elapsed = time.monotonic() - start
    status, detail = classify_result(returncode, output, timed_out, memcapped)
    if status != STATUS_PASS and not detail and output.strip():
        detail = output.strip().splitlines()[-1][:240]

    return LedgerRecord(
        module=module,
        olean_sha256=sha,
        status=status,
        elapsed_s=round(elapsed, 3),
        max_vm_rss_mb=round(max_rss, 1),
        max_rss_anon_mb=round(max_anon, 1),
        returncode=returncode,
        timestamp=now_iso,
        detail=detail,
        artifacts=artifacts,
    )


# ---------------------------------------------------------------------------
# Content-addressed JSONL ledger (atomic rewrite)
# ---------------------------------------------------------------------------

def load_ledger(ledger_path: Path) -> Dict[Tuple[str, str], LedgerRecord]:
    records: Dict[Tuple[str, str], LedgerRecord] = {}
    if not ledger_path.is_file():
        return records
    with ledger_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            try:
                raw = json.loads(line)
                rec = LedgerRecord(
                    module=raw["module"],
                    olean_sha256=raw["olean_sha256"],
                    status=raw["status"],
                    elapsed_s=float(raw.get("elapsed_s", 0.0)),
                    max_vm_rss_mb=float(raw.get("max_vm_rss_mb", 0.0)),
                    max_rss_anon_mb=float(raw.get("max_rss_anon_mb", 0.0)),
                    returncode=raw.get("returncode"),
                    timestamp=raw.get("timestamp", ""),
                    detail=raw.get("detail", ""),
                    artifacts=tuple(raw.get("artifacts", ())),
                )
                records[rec.key] = rec
            except (KeyError, ValueError, json.JSONDecodeError):
                continue
    return records


def save_ledger_atomic(
    ledger_path: Path,
    records: Dict[Tuple[str, str], LedgerRecord],
) -> None:
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        prefix=".leanchecker_ledger_",
        suffix=".tmp",
        dir=str(ledger_path.parent),
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            for key in sorted(records.keys()):
                fh.write(json.dumps(asdict(records[key]), sort_keys=True) + "\n")
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, ledger_path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


# ---------------------------------------------------------------------------
# Allowlist parsing & shrink-only enforcement
# ---------------------------------------------------------------------------

def load_allowlist(path: Optional[Path]) -> Set[str]:
    if path is None or not path.is_file():
        return set()
    entries: Set[str] = set()
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            stripped = line.split("#", 1)[0].strip()
            if not stripped:
                continue
            # First whitespace-delimited token is the module name.
            entries.add(stripped.split()[0])
    return entries


# ---------------------------------------------------------------------------
# Main orchestration
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Run content-addressed leanchecker sweep.")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--changed-since",
        type=Path,
        help="CI mode: check .olean* artifacts newer than this marker file.",
    )
    mode.add_argument(
        "--all",
        action="store_true",
        help="Milestone mode: check all modules under --src-root not PASS in ledger.",
    )
    mode.add_argument(
        "--modules",
        nargs="+",
        metavar="MODULE",
        help="Explicit mode: check the specified module(s) only.",
    )

    p.add_argument("--src-root", type=Path, default=Path("src"))
    p.add_argument("--olean-root", type=Path, default=Path(".lake/build/lib/lean"))
    p.add_argument("--roots", nargs="+", default=list(DEFAULT_ROOTS))
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--timeout", type=float, default=600.0, help="Per-module timeout (seconds).")
    p.add_argument(
        "--memcap-rss-mb",
        type=float,
        default=8192.0,
        help="Per-module VmRSS cap in MB (0 disables). Default 8192 MB (leaves headroom above Main's ~6.0 GB shared .olean mmap floor).",
    )
    p.add_argument(
        "--memcap-anon-mb",
        type=float,
        default=0.0,
        help="Per-module RssAnon cap in MB (0 disables; e.g. 1024 for strict U2).",
    )
    p.add_argument("--poll-interval", type=float, default=0.2)
    p.add_argument("--ledger", type=Path, default=Path("data/leanchecker_ledger.jsonl"))
    p.add_argument("--no-ledger", action="store_true", help="Do not read or write ledger.")
    p.add_argument("--allowlist", type=Path, default=None)
    p.add_argument("--leanchecker-bin", type=str, default=None)
    p.add_argument(
        "--use-lake-env",
        action="store_true",
        help="Invoke `lake env leanchecker` per module instead of caching LEAN_PATH once.",
    )
    p.add_argument("--dry-run", action="store_true", help="Print plan without running leanchecker.")
    return p.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    memcap_rss = args.memcap_rss_mb if args.memcap_rss_mb > 0 else None
    memcap_anon = args.memcap_anon_mb if args.memcap_anon_mb > 0 else None
    allowlist = load_allowlist(args.allowlist)
    use_ledger = not args.no_ledger
    ledger = load_ledger(args.ledger) if use_ledger else {}

    # 1. Discover targets.
    universe: Optional[List[str]] = None
    if args.src_root.is_dir():
        universe = discover_all_modules(args.src_root, args.roots)

    if args.changed_since is not None:
        candidates = discover_changed_modules(args.olean_root, args.changed_since, args.roots)
        mode_name = f"changed-since ({args.changed_since})"
    elif args.modules is not None:
        candidates = list(dict.fromkeys(args.modules))
        mode_name = f"modules ({len(candidates)})"
    else:
        if universe is None:
            print(f"ERROR: source root not found: {args.src_root}", file=sys.stderr)
            return 2
        candidates = universe
        mode_name = "all"

    # 2. Skip modules whose current combined SHA-256 is already PASS in ledger (in --all mode).
    to_check: List[str] = []
    skipped_cached = 0
    for mod in candidates:
        if args.all and use_ledger:
            try:
                sha, _ = compute_module_sha256(args.olean_root, mod)
            except FileNotFoundError:
                continue
            prev = ledger.get((mod, sha))
            if prev is not None and prev.status == STATUS_PASS:
                skipped_cached += 1
                continue
        to_check.append(mod)

    phase1, phase2 = partition_prefix_parents(to_check, universe=universe)
    print(
        f"leanchecker-sweep [{mode_name}]: candidates={len(candidates)} "
        f"cached_pass={skipped_cached} to_check={len(to_check)} "
        f"(phase1_parallel={len(phase1)}, phase2_solo={len(phase2)}) "
        f"jobs={args.jobs} allowlist={len(allowlist)}"
    )

    if args.dry_run:
        for mod in phase1:
            print(f"  [phase1] {mod}")
        for mod in phase2:
            print(f"  [phase2-solo] {mod}")
        return 0

    if not to_check:
        if args.all and args.allowlist is not None:
            # Check for stale allowlist entries using ledger/universe.
            stale = _find_stale_allowlist_all(allowlist, universe or [], args.olean_root, ledger)
            if stale:
                print(f"STALE ALLOWLIST ENTRIES ({len(stale)}):", file=sys.stderr)
                for mod in stale:
                    print(f"  - {mod}", file=sys.stderr)
                return 1
        print("No modules to check.")
        return 0

    # 3. Resolve runner and initialize file-budget gate.
    cmd_prefix, env = build_runner_command(args.leanchecker_bin, args.use_lake_env)
    gate = FileBudgetGate()
    est_fds = gate.estimate_fds()
    results: List[LedgerRecord] = []
    ledger_lock = threading.Lock()

    def _run_and_record(mod: str) -> LedgerRecord:
        rec = check_one_module(
            module=mod,
            olean_root=args.olean_root,
            cmd_prefix=cmd_prefix,
            env=env,
            timeout_s=args.timeout,
            memcap_rss_mb=memcap_rss,
            memcap_anon_mb=memcap_anon,
            poll_s=args.poll_interval,
            gate=gate,
            est_fds=est_fds,
        )
        tag = f"[{rec.status}]"
        print(
            f"  {tag:10s} {rec.module} "
            f"({rec.elapsed_s:.2f}s, rss={rec.max_vm_rss_mb:.1f}MB, anon={rec.max_rss_anon_mb:.1f}MB)"
            + (f" — {rec.detail}" if rec.detail else ""),
            flush=True,
        )
        if use_ledger:
            with ledger_lock:
                ledger[rec.key] = rec
        return rec

    # Phase 1: non-prefix modules in parallel.
    if phase1:
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            futs = [pool.submit(_run_and_record, mod) for mod in phase1]
            for fut in concurrent.futures.as_completed(futs):
                results.append(fut.result())

    # Phase 2: prefix-parent modules strictly solo.
    if phase2:
        print(f"Phase 2 (prefix-parent isolation, solo): {len(phase2)} module(s)", flush=True)
        for mod in phase2:
            results.append(_run_and_record(mod))

    if use_ledger:
        save_ledger_atomic(args.ledger, ledger)

    # 4. Summarize & enforce shrink-only allowlist.
    counts: Dict[str, int] = {}
    unexpected_failures: List[LedgerRecord] = []
    allowlisted_failures: List[LedgerRecord] = []
    stale_allowlisted: List[str] = []

    for rec in sorted(results, key=lambda r: r.module):
        counts[rec.status] = counts.get(rec.status, 0) + 1
        if rec.status == STATUS_PASS:
            if rec.module in allowlist:
                stale_allowlisted.append(rec.module)
        elif rec.module in allowlist:
            allowlisted_failures.append(rec)
        else:
            unexpected_failures.append(rec)

    if args.all and args.allowlist is not None:
        # Also detect allowlisted modules removed from src/ or already PASS in ledger.
        checked_mods = {r.module for r in results}
        extra_stale = _find_stale_allowlist_all(
            allowlist - checked_mods, universe or [], args.olean_root, ledger
        )
        stale_allowlisted.extend(extra_stale)
        stale_allowlisted = sorted(set(stale_allowlisted))

    print("\nSummary:", ", ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    if allowlisted_failures:
        print(f"Allowlisted failures ({len(allowlisted_failures)}):")
        for rec in allowlisted_failures:
            print(f"  - {rec.module}: {rec.status} ({rec.elapsed_s:.1f}s)")

    exit_code = 0
    if unexpected_failures:
        exit_code = 1
        print(f"\nERROR: {len(unexpected_failures)} non-allowlisted failure(s):", file=sys.stderr)
        for rec in unexpected_failures:
            print(f"  - {rec.module}: {rec.status} — {rec.detail}", file=sys.stderr)

    if stale_allowlisted:
        exit_code = 1
        print(
            f"\nERROR: {len(stale_allowlisted)} stale allowlist entry(ies) "
            "(now PASS or removed — delete from allowlist):",
            file=sys.stderr,
        )
        for mod in stale_allowlisted:
            print(f"  - {mod}", file=sys.stderr)

    return exit_code


def _find_stale_allowlist_all(
    allowlist: Set[str],
    universe: Sequence[str],
    olean_root: Path,
    ledger: Dict[Tuple[str, str], LedgerRecord],
) -> List[str]:
    universe_set = set(universe)
    stale: List[str] = []
    for mod in sorted(allowlist):
        if mod not in universe_set:
            stale.append(mod)
            continue
        try:
            sha, _ = compute_module_sha256(olean_root, mod)
        except FileNotFoundError:
            continue
        prev = ledger.get((mod, sha))
        if prev is not None and prev.status == STATUS_PASS:
            stale.append(mod)
    return stale


if __name__ == "__main__":
    if hasattr(signal, "SIGPIPE"):
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    raise SystemExit(main())
