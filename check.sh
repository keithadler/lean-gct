#!/bin/sh
set -eu
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' Studio.lean LeanGCT.lean LeanGCT/*.lean Audit.lean; then
  echo 'Unexpected proof placeholder or trust extension' >&2
  exit 1
fi
lake build
lake env lean Audit.lean
lake env lean "$PWD/Studio.lean"
