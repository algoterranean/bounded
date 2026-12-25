#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p tmp/pdfs output/pdf
for round in 1 2
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs Geometry_and_Independence.tex > tmp/pdfs/build.log || { tail -40 tmp/pdfs/build.log ; exit 1 ; }
done
cp tmp/pdfs/Geometry_and_Independence.pdf output/pdf/
pdfinfo output/pdf/Geometry_and_Independence.pdf | grep Pages
