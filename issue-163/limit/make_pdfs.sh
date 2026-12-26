#!/usr/bin/env bash
# Rebuild the six papers in an isolated directory and compare all attachments.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_*.py "$directory/"
(
  cd "$directory"
  for doc in coupled quantitative scales perturbations arcs lenses; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -aE '(Overfull|undefined references|multiply defined|LaTeX Warning|Package hyperref Warning)' "$doc.log"; then exit 1; fi
    if [[ -e "check_$doc.py" ]]; then
      mkdir "$doc"
      pdfdetach -saveall -o "$doc" "$doc.pdf"
      cmp "check_$doc.py" "$doc/check_$doc.py"
    fi
  done
)
cp "$directory"/*.pdf .
