#!/bin/sh
# Build everything, print axioms, and fail on any sorry.
# The axiom reports are saved to axioms.txt (Check.lean) and axioms_cand.txt (CheckCand.lean).
set -e
cd "$(dirname "$0")"
lake build
out=$(lake env lean Check.lean 2>&1 || true)
echo "$out"
printf '%s\n' "$out" > axioms.txt
lake env lean CheckCand.lean > axioms_cand.txt 2>&1 || true
if echo "$out" | grep -q sorryAx || grep -q sorryAx axioms_cand.txt; then
  echo "FAIL: sorryAx found"; exit 1
fi
if echo "$out" | grep -q "error" || grep -q "error" axioms_cand.txt; then
  echo "FAIL: error"; exit 1
fi
echo "OK: no sorry; all theorems checked. Reports: axioms.txt, axioms_cand.txt"
