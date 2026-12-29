#!/usr/bin/env bash
# The Lean, C, report and simulation checks one after the other, with the `lean` and `lake` on the
# PATH. `python3 verify.py` runs these and more in a temporary copy, and gives a verdict. This
# script works in place: it writes report/build/main.pdf and sim/results.json again, and the
# integrity step of verify.py then reports each of them whose bytes have changed.
#   LEAN4CHECKER=/path/to/lean4checker  also sends every declaration through Lean's own kernel again
#   CBMC=/path/to/cbmc                  also compares c/ccp.c with c/ccp_spec.h on all inputs
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== Lean: $(lean --version)"
lake build CosmicCovenant Tests          # library, tests, axiom audit
echo "== compiled C against the Lean definitions, on test cases"
lake build difftest && .lake/build/bin/difftest
echo "== companion report (generated sources, coverage, name checks)"
scripts/report.sh
echo "== simulations (a proved formula that fails in a run stops the script)"
python3 sim/simulate.py
echo "== library and tests as one file"
one=$(mktemp -d)/all.lean
python3 scripts/amalgamate.py > "$one" && lean "$one"
if [[ -n "${LEAN4CHECKER:-}" ]]; then
  echo "== lean4checker: every declaration through Lean's own kernel a second time"
  lake env "$LEAN4CHECKER" CosmicCovenant
  lake env "$LEAN4CHECKER" Tests
  lake env "$LEAN4CHECKER" --fresh Tests.KernelTests    # Lean's core library included
else
  echo "== lean4checker: NOT RUN, LEAN4CHECKER is not set"
fi
if [[ -n "${CBMC:-}" ]]; then
  echo "== CBMC: c/ccp.c against c/ccp_spec.h, a C copy of the Lean definitions made by hand"
  CBMC="$CBMC" scripts/cbmc.sh
else
  echo "== CBMC: NOT RUN, CBMC is not set"
fi
echo "== every check that ran has passed"
