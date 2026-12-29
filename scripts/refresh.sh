#!/usr/bin/env bash
# Regenerate everything that is derived from the Lean sources, in the order the checks expect.
# Run after any change to the library, the report entries or any tracked file, then run
# `python3 verify.py --strict` from a clean copy. See CLAUDE.md for the full procedure.
set -euo pipefail
cd "$(dirname "$0")/.."
# Lake repeats an old audit when no module it imports has changed, so the compiled tests go first and
# the audit runs again. (Lean 4.36.0 keeps them one folder deeper than 4.14.0.)
rm -rf .lake/build/lib/Tests* .lake/build/lib/lean/Tests*
log=$(mktemp); if ! lake build >"$log" 2>&1; then grep -E "error" "$log" | head -20; echo "the build failed; nothing was refreshed"; exit 1; fi
grep -E "audited declarations|warning" "$log" || true; rm -f "$log"
lake env lean report/DumpDecls.lean >/dev/null
python3 report/gen.py
python3 scripts/amalgamate.py > CosmicCovenant_all.lean
# Typesetting leftovers must not enter the manifest: keep only the tracked build outputs.
find report/build guide/build -type f ! -name main.pdf ! -name decls.jsonl -delete
# The description for software agents takes its numbers from artifact.json.
python3 scripts/agents.py
python3 scripts/make_manifest.py
