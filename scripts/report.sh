#!/usr/bin/env bash
# Regenerate and check the companion report (report/build/main.pdf).
#  1. Regenerate the Lean examples and numeral checks from report/spec.py; fail if the committed
#     copies differ (the report and the Lean proofs must come from the same source).
#  2. Dump every declaration, resolve every cited name and check that every documented theorem
#     has a base-10 / base-2 translation (report/gen.py exits non-zero otherwise).
#  3. If xelatex is available, typeset the PDF (three passes for the table of contents).
set -euo pipefail
cd "$(dirname "$0")/.."
cp CosmicCovenant/Representations/Examples.lean /tmp/Examples.lean.committed
cp Tests/ReportNumerals.lean /tmp/ReportNumerals.lean.committed
python3 report/gen_lean.py
diff -q /tmp/Examples.lean.committed CosmicCovenant/Representations/Examples.lean
diff -q /tmp/ReportNumerals.lean.committed Tests/ReportNumerals.lean
lake build CosmicCovenant
lake env lean report/DumpDecls.lean
python3 report/gen.py
lake build Tests                       # includes the regenerated Tests/ReportNames.lean
if command -v xelatex >/dev/null; then
  (cd report && for i in 1 2 3; do
     TEXINPUTS=.:build: xelatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex >/dev/null
   done)
  echo "== report/build/main.pdf ($(pdfinfo report/build/main.pdf 2>/dev/null | awk '/Pages/ {print $2}') pages)"
fi
