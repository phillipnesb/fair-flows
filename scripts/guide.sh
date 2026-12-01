#!/usr/bin/env bash
# Build the companion guide (guide/build/main.pdf): figures from exact simulations, a check of
# every number, exercise answer and Lean name it quotes, then XeLaTeX (three passes).
# Needs report/build/decls.jsonl (run scripts/report.sh first) and sim/results.json.
set -euo pipefail
cd "$(dirname "$0")/../guide"
python3 figures.py >/dev/null
python3 checks.py
for i in 1 2 3; do
  TEXINPUTS=.:build: xelatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex >/dev/null
done
if grep -qE "Overfull|undefined" build/main.log; then echo "layout warnings in guide/build/main.log"; exit 1; fi
echo "== guide/build/main.pdf ($(pdfinfo build/main.pdf 2>/dev/null | awk '/Pages/ {print $2}') pages)"
