#!/usr/bin/env bash
# Run from any directory with Lean on PATH. No extra Python packages needed.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_sources.py
lake build
lake env lean Audit.lean | python3 scripts/check_sources.py --audit
