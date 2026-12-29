#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
"$L" ClosureLogic.lean
PYTHONDONTWRITEBYTECODE=1 python -u check.py
