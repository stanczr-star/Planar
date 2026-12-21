#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build
mkdir -p .lake
lake env lean Audit.lean | tee .lake/axioms.txt
python3 scripts/sources.py check .lake/axioms.txt
python3 scripts/sources.py single > .lake/Michie_King_evolution.lean
lake env lean .lake/Michie_King_evolution.lean
echo "PASS. The single-file edition compiled."
