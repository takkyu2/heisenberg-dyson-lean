#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
unset LEAN_PATH LEAN_SRC_PATH
JOBS=${VERIFY_JOBS:-4}
mkdir -p .lake/audit
export DYSON_LOG
DYSON_LOG=$(mktemp -d .lake/audit/run.XXXXXXXX)
echo "Verification logs in $DYSON_LOG"
python3 -u scripts/measure.py python3 -u scripts/check.py run "$JOBS" 2>&1 | tee "$DYSON_LOG/verify.log"
