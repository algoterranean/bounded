#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="${LEAN_BIN:-../../../../../../toolchains/lean-4.26.0-linux/bin/lean}"
"$L" TopKSLP2572.lean >proof.log 2>&1
"$L" BitRead2572.lean >bit.log 2>&1
! grep -E 'error:|sorryAx' proof.log bit.log
python controls.py >controls.log
