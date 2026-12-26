#!/usr/bin/env bash
# Run from this directory. Rebuild all three papers in a fresh temporary folder.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_*.py "$directory/"
(
  cd "$directory"
  for doc in cycles jumps stability; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -E '(Overfull|undefined references|multiply defined|LaTeX Warning|Package hyperref Warning)' "$doc.log"; then exit 1; fi
    if [[ -e "check_$doc.py" ]]; then
      pdfdetach -save 1 -o "extracted_$doc.py" "$doc.pdf"
      cmp "check_$doc.py" "extracted_$doc.py"
    fi
  done
)
cp "$directory"/*.pdf .
