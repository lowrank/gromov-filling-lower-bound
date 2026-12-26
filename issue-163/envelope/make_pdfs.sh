#!/usr/bin/env bash
# Run in this directory. Build all five manuscripts in a clean temporary folder.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_envelope.py ./check_fan.py "$directory/"
(
  cd "$directory"
  for doc in coupling clairaut envelope multiple_caps fan; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -E '(Overfull|undefined references|multiply defined)' "$doc.log"; then exit 1; fi
  done
  pdfdetach -save 1 -o extracted.py envelope.pdf
  cmp check_envelope.py extracted.py
  pdfdetach -save 1 -o fan_extracted.py fan.pdf
  cmp check_fan.py fan_extracted.py
)
cp "$directory"/*.pdf .
