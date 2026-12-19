#!/bin/sh
# Build everything, print axioms, and fail on any sorry.
set -e
cd "$(dirname "$0")"
lake build
out=$(lake env lean Check.lean 2>&1)
echo "$out"
if echo "$out" | grep -q sorryAx; then
  echo "FAIL: sorryAx found"; exit 1
fi
if echo "$out" | grep -q "error"; then
  echo "FAIL: error"; exit 1
fi
echo "OK: no sorry; all theorems checked."
