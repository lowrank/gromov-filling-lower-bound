#!/usr/bin/env bash
# Run from the pattern directory. Only the PDFs listed below are overwritten.
set -euo pipefail
directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
cp ./*.tex ./check_*.py momentum.pdf "$directory/"
zip -q -X "$directory/verifier.zip" supplement/*.py supplement/*.gz -x 'supplement/check_transport.py' 'supplement/directions.bin.gz'
zip -q -X "$directory/transport.zip" supplement/check_transport.py supplement/directions.bin.gz supplement/pole160.json.gz
(
  cd "$directory"
  for doc in filling transport semicircle stops midpoints; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "$doc.tex"
    if grep -aE '(Overfull|undefined references|multiply defined|LaTeX Warning|Package hyperref Warning)' "$doc.log"; then exit 1; fi
    case "$doc" in
      filling) file=verifier.zip ;;
      transport) file=transport.zip ;;
      stops) continue ;;
      *) file=check_$doc.py ;;
    esac
    pdfdetach -save 1 -o extracted "$doc.pdf"
    cmp "$file" extracted
  done
)
cp "$directory"/{filling,transport,semicircle,stops,midpoints}.pdf .
