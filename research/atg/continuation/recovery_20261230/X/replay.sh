#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for role in A D R ROOT Z; do
  for f in "$role"/*.lean; do
    [ -f "$f" ] || continue
    echo "=== $f ==="
    "$lean" "$f"
  done
done
(cd G/kernels
for n in GradedTruth2484 Amplification2492 FiniteReflection2500 Plateau2508; do
  echo "=== G/kernels/$n.lean ==="
  "$lean" -o "$tmp/$n.olean" "$n.lean"
done)
(cd ../../formalization; "$lean" -o "$tmp/PaperII.olean" PaperII.lean)
for n in FiniteRosterRecovered NativeRosterRecovered IntegerATARecovered TensorRecovered; do
  echo "=== L/$n.lean ==="
  "$lean" -o "$tmp/$n.olean" "L/$n.lean"
done
