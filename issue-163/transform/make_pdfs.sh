#!/usr/bin/env bash
# Rebuild the four papers in an isolated directory and compare all attachments.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_*.py "$directory/"
(
  cd "$directory"
  for doc in gauge transfer current channels; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -E '(Overfull|undefined references|multiply defined|LaTeX Warning|Package hyperref Warning)' "$doc.log"; then exit 1; fi
    if [[ -e "check_$doc.py" ]]; then
      mkdir "$doc"
      pdfdetach -saveall -o "$doc" "$doc.pdf"
      cmp "check_$doc.py" "$doc/check_$doc.py"
    fi
  done
  cmp check_gauge.py transfer/check_gauge.py
)
cp "$directory"/*.pdf .
