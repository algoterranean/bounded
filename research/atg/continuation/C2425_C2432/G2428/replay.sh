#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$(realpath ../../../../..)
lean="${LEAN_BIN:-$(realpath "$root/../toolchains/lean-4.26.0-linux/bin/lean")}"
kernel=../../C2417_C2424/G2420
mkdir -p olean
export LEAN_PATH="$(realpath olean):$root/.replication/seven-syntax/olean:$root/.replication/seven-2417/olean:$root/.replication/seven-new:$root/.replication/mathlib4/.lake/build/lib/lean:$(find "$root/.replication/mathlib4/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:)"
for name in PIND Collection Sharp Normalize Sigma; do
    "$lean" --root="$kernel" -o "olean/$name.olean" "$kernel/$name.lean" > "$name.log" 2>&1
done
"$lean" --root=../../C2417_C2424/ROOT2423 -o olean/SevenNativeTheory2423.olean ../../C2417_C2424/ROOT2423/SevenNativeTheory2423.lean > native-theory.log 2>&1
for name in NativeQuotient NativeSharp NativeSigma FullAdapter NativeSharpCode2428 NativeHalvingCode2428 NativeBisectionCode2428 NativeSharpActual NativeArithmetic FullArithOps; do
  "$lean" -o "olean/$name.olean" "$name.lean" > "$name.log" 2>&1
done
