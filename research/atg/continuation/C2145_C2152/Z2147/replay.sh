#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SELF="$PWD"
PYTHONDONTWRITEBYTECODE=1 python extract.py
mkdir -p /tmp/Z2147-base
cp /tmp/Z2147-base.lean /tmp/Z2147-base/Z2147base.lean
cp GateObject.lean /tmp/Z2147-base/GateObject.lean
printf 'import Z2147base\n' > /tmp/Z2147-base/D2146inc.lean
cat ../D2146/BaseComplete.lean >> /tmp/Z2147-base/D2146inc.lean
L=/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean
cd /tmp/Z2147-base
"$L" -o Z2147base.olean Z2147base.lean
LEAN_PATH=. "$L" -o GateObject.olean GateObject.lean
LEAN_PATH=. "$L" -o D2146inc.olean D2146inc.lean
LEAN_PATH=. "$L" "$SELF/Integration.lean"
