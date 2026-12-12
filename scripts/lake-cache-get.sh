#!/usr/bin/env bash
# Copied from scripts/lake-cache-get.sh of leanprover-community/riemann-hypothesis (main).
set -euo pipefail

if [[ "$#" != 1 || "$1" != get ]]; then
  echo 'Usage: lake exe cache get' >&2
  exit 2
fi

RH_CACHE_ROOT="$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$RH_CACHE_ROOT"

# Check the Python 3.11 requirement (README.md) before running scripts/tauceti-cache-get.py and scripts/seed-cache-get.py.
if ! python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
  RH_CACHE_PYTHON="$(command -v python3 >/dev/null && python3 --version 2>&1 || echo none)"
  echo "lake exe cache get needs Python 3.11 or newer as python3; found: $RH_CACHE_PYTHON" >&2
  exit 1
fi

# Mathlib's parallel unpacker and our 500 parallel downloads exceed the usual 1024-file soft limit.
# Best effort: macOS may refuse values above kern.maxfilesperproc even when the hard limit is unlimited.
RH_CACHE_FD_HARD="$(ulimit -Hn)"
RH_CACHE_FD_WANT=65536
if [[ "$RH_CACHE_FD_HARD" != unlimited && "$RH_CACHE_FD_HARD" -lt "$RH_CACHE_FD_WANT" ]]; then
  RH_CACHE_FD_WANT="$RH_CACHE_FD_HARD"
fi
if ! ulimit -Sn "$RH_CACHE_FD_WANT" 2>/dev/null; then
  RH_CACHE_FD_MAX="$(sysctl -n kern.maxfilesperproc 2>/dev/null || true)"
  if ! { [[ -n "$RH_CACHE_FD_MAX" ]] && ulimit -Sn "$RH_CACHE_FD_MAX" 2>/dev/null; }; then
    echo "warning: could not raise the open-file limit above $(ulimit -Sn); downloads may fail" >&2
  fi
fi

# Qualify Mathlib's executable because this package also supplies a cache target.
printf 'Fetching Mathlib cache...\n'
MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}" \
  lake exe mathlib/cache get

# Cache URLs live in lakefile.toml; users need no separate configuration file.
export LAKE_CACHE_DIR="$RH_CACHE_ROOT/.lake/cache"

# Tau Ceti's oleans come from Tau Ceti's own public cache (service tauceti-public in lakefile.toml).
# tauceti-cache-get.py first checks that Tau Ceti and this project pin the same Mathlib commit.
printf 'Fetching Tau Ceti cache...\n'
python3 scripts/tauceti-cache-get.py

# seed-cache-get.py discovers the best pin-compatible ci-cache-seed-* GitHub prerelease
# (exact HEAD, nearest ancestor, or newest compatible), verifies part checksums, and unpacks
# .lake/build; exit 3 means no compatible seed exists yet.
printf 'Fetching repository seed cache...\n'
RH_CI_CACHE_STATUS=0
python3 scripts/seed-cache-get.py || RH_CI_CACHE_STATUS=$?
case "$RH_CI_CACHE_STATUS" in
  3) echo 'No compatible seed cache matches these build pins; use lake build.' >&2
     RH_CI_CACHE_STATUS=0 ;;
esac
exit "$RH_CI_CACHE_STATUS"
