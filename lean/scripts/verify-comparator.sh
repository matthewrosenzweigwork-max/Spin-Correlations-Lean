#!/usr/bin/env bash
# Runs `lake comparator` of the project's toolchain: it compares the statements and all definitions
# behind them in Challenge.lean with those of the library, checks the axioms, and has the proofs checked by
# Lean's kernel and by the independent kernels of the toolchain.
# (`--paranoid` selects all of them.)
# Usage: scripts/verify-comparator.sh [NAME ...]   (default: every directory of SpinCorrelationsComparator)
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null 2>&1 || { echo "error: bubblewrap (bwrap) is required" >&2; exit 1; }
[ $# -gt 0 ] || set -- $(cd SpinCorrelationsComparator && ls -d */ | tr -d /)
[ $# -gt 0 ] || { echo "error: no configuration found" >&2; exit 1; }
for name in "$@"; do
  echo "== SpinCorrelationsComparator/$name"
  lake comparator --config "SpinCorrelationsComparator/$name/comparator.json" --paranoid
done
