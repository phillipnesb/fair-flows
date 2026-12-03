#!/usr/bin/env bash
# Regenerate everything that is derived from the Lean sources, in the order the checks expect.
# Run after any change to the library, the report entries or any tracked file, then run
# `python3 verify.py --strict` from a clean copy. See CLAUDE.md for the full procedure.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build 2>&1 | grep -E "audited declarations|error|warning" || true
lake env lean report/DumpDecls.lean >/dev/null
python3 report/gen.py
python3 scripts/amalgamate.py > CosmicCovenant_all.lean
# Typesetting leftovers must not enter the manifest: keep only the tracked build outputs.
find report/build guide/build -type f ! -name main.pdf ! -name decls.jsonl -delete
# The description for software agents takes its numbers from artifact.json.
python3 scripts/agents.py
python3 scripts/make_manifest.py
