#!/usr/bin/env bash
# Full local verification. Uses the `lean`/`lake` on PATH.
#   LEAN4CHECKER=/path/to/lean4checker  also replays every module through a fresh kernel.
#   CBMC=/path/to/cbmc                  also runs the bit-precise C proofs (slow).
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== Lean: $(lean --version)"
lake build CosmicCovenant Tests          # library, kernel tests, axiom audit (fails on bad axioms)
echo "== C differential test"
lake build difftest && .lake/build/bin/difftest
echo "== companion report (generation, coverage, name checks)"
scripts/report.sh
echo "== simulations (every proved formula asserted on every run)"
python3 sim/simulate.py
echo "== single-file amalgamation"
python3 scripts/amalgamate.py > /tmp/CosmicCovenant_all.lean && lean /tmp/CosmicCovenant_all.lean
if [[ -n "${LEAN4CHECKER:-}" ]]; then
  echo "== lean4checker"
  lake env "$LEAN4CHECKER" CosmicCovenant
  lake env "$LEAN4CHECKER" Tests
  lake env "$LEAN4CHECKER" --fresh Tests.KernelTests
fi
if [[ -n "${CBMC:-}" ]]; then
  echo "== CBMC"
  CBMC="$CBMC" scripts/cbmc.sh
fi
echo "== all checks passed"
