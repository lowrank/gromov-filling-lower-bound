#!/usr/bin/env bash
# Run from the disk directory. Only the four listed PDFs are overwritten.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_*.py "$directory/"
(
  cd "$directory"
  for doc in hardy cap blocks passages; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -aE '(Overfull|undefined references|multiply defined|LaTeX Warning|Package hyperref Warning)' "$doc.log"; then exit 1; fi
    pdfdetach -save 1 -o extracted "$doc.pdf"
    cmp "check_$doc.py" extracted
  done
)
cp "$directory"/{hardy,cap,blocks,passages}.pdf .
