#!/usr/bin/env bash
# Run in the loss folder. The source and supplement can be read-only.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp loss.tex "$directory/"
zip -q -X "$directory/verifier.zip" supplement/*.py supplement/*.gz
(
  cd "$directory"
  latexmk -pdf -interaction=nonstopmode -halt-on-error loss.tex
  if grep -E '(Overfull|undefined references|multiply defined)' loss.log; then exit 1; fi
  pdfdetach -save 1 -o extracted.zip loss.pdf
  cmp verifier.zip extracted.zip
)
cp "$directory/loss.pdf" loss.pdf
