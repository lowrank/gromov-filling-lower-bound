#!/usr/bin/env bash
# Run in this directory. Build all four manuscripts in a clean temporary folder.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_envelope.py "$directory/"
(
  cd "$directory"
  for doc in coupling clairaut envelope multiple_caps; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -E '(Overfull|undefined references|multiply defined)' "$doc.log"; then exit 1; fi
  done
  pdfdetach -save 1 -o extracted.py envelope.pdf
  cmp check_envelope.py extracted.py
)
cp "$directory"/*.pdf .
