#!/bin/sh
# Thin wrapper: ./verify.sh [--tier quick|standard|full] [--strict] ...  (see verify.py --help)
cd "$(dirname "$0")" || exit 1
if command -v python3 >/dev/null 2>&1; then exec python3 verify.py "$@"; fi
if command -v python >/dev/null 2>&1; then exec python verify.py "$@"; fi
echo "Python 3.8+ is required (https://www.python.org/downloads/)"; exit 1
