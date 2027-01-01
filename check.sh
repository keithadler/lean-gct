#!/bin/sh
set -eu
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' Studio.lean scripts/Generations.lean scripts/Waves.lean scripts/CheckClassification.lean LeanGCT.lean LeanGCT/*.lean LeanGCT/Widths/*.lean LeanGCT/Rings/*.lean Audit.lean; then
  echo 'Unexpected proof placeholder or trust extension' >&2
  exit 1
fi
lake build
lake env lean Audit.lean
lake env lean scripts/CheckClassification.lean
lake env lean "$PWD/Studio.lean"
actual=$(lake env lean --run scripts/Generations.lean)
printf '%s\n' "$actual" | cmp - widget/Rule30.json

# Replay the browser's gate-delay traces with the definitions used in the proofs.
if command -v node >/dev/null; then
  cases=$(mktemp)
  trap 'rm -f "$cases"' EXIT
  node scripts/machine-test.mjs "$cases"
  node scripts/hessian-test.mjs
  lake env lean --run scripts/Waves.lean "$cases"
else
  echo 'Node.js not found: skipped the browser trace comparison' >&2
fi
