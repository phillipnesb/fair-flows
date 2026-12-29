#!/usr/bin/env bash
# CBMC on the C code, for all 64-bit inputs: the functions of c/ccp.c return what c/ccp_spec.h
# returns, and no + or - wraps around. ccp_spec.h is a copy in C, made by hand, of the Lean
# definitions. This script does not compare that copy with the Lean text.
# Needs CBMC 6 (tested with 6.11.0). Takes about half a minute.
set -euo pipefail
cd "$(dirname "$0")/.."
CBMC=${CBMC:-cbmc}
for h in harness_donor harness_guard harness_route harness_move; do
  echo "== $h"
  # CBMC reports SUCCESS for a property that no input can reach. So properties of functions this
  # harness does not call are dropped, and the first run asks for an input that reaches each one.
  run=("$CBMC" c/cbmc_harness.c c/ccp.c --function "$h" --unsigned-overflow-check
       --drop-unused-functions --sat-solver cadical)
  "${run[@]}" --cover assertion --no-unwinding-assertions |
    grep -E "^\*\* [0-9]+ of [0-9]+ covered \(100" || { echo "a property is out of reach"; exit 1; }
  "${run[@]}" | grep -E "assertion|FAILURE|^\*\* [0-9]+ of|^VERIFICATION"
done
