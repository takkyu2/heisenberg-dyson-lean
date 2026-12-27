#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p .lake/audit
config=$(mktemp .lake/audit/comparator.XXXXXXXX)
trap 'rm -f -- "$config"' EXIT
checker=${CON_RON:-/opt/palomar/bin/con-ron}
python3 scripts/check.py config "$config" "$checker"
echo "Sandbox $(${COMPARATOR_BWRAP:-bwrap} --version)"
lake comparator --config "$config"
