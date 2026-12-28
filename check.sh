#!/bin/sh
set -eu
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' Studio.lean scripts/Generations.lean LeanGCT.lean LeanGCT/*.lean Audit.lean; then
  echo 'Unexpected proof placeholder or trust extension' >&2
  exit 1
fi
lake build
lake env lean Audit.lean
lake env lean "$PWD/Studio.lean"
actual=$(lake env lean --run scripts/Generations.lean)
printf '%s\n' "$actual" | cmp - widget/Rule30.json
