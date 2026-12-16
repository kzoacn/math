#!/usr/bin/env bash
# Run from the Lean 4.37 certified directory.
set -euo pipefail
cd "$(dirname "$0")"
lake env lean --version
targets=(+ECSolve)
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
for file in ECSolve/*.lean DLog/*.lean ../formal/ECIdentity/*.lean auxiliary/*.lean; do
  name=${file#../formal/}
  name=${name#auxiliary/}
  name=${name%.lean}
  name=${name//\//.}
  targets+=("+$name")
  printf 'import %s\n' "$name" >> "$audit"
done
lake build "${targets[@]}"
cat Audit.lean >> "$audit"
lake env lean "$audit"
lake env leanchecker -v ECSolve.PaperSphereEndToEnd ECSolve.PaperSphereFields
