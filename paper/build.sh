#!/bin/sh
set -eu

pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex

if grep -E "LaTeX Warning:.*(Reference|Citation).*undefined|There were undefined" paper.log; then
  echo "Build completed with undefined references or citations." >&2
  exit 1
fi

echo "Successfully built paper.pdf."
