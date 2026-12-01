#!/usr/bin/env bash
# Bit-precise proof that c/ccp.c equals the Lean specifications for all 64-bit inputs and never
# overflows. Requires CBMC (tested with 6.11.0). The route harness takes several minutes.
set -euo pipefail
cd "$(dirname "$0")/.."
CBMC=${CBMC:-cbmc}
for h in harness_donor harness_guard harness_route; do
  echo "== $h"
  "$CBMC" c/cbmc_harness.c c/ccp.c --function "$h" \
    --unsigned-overflow-check --signed-overflow-check --undefined-shift-check --div-by-zero-check \
    | grep -E "assertion|VERIFICATION"
done
