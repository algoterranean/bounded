#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$HERE/../.." && pwd)
ROOT=$(cd "$R/../../.." && pwd)
L=${LEAN:-$ROOT/../toolchains/lean-4.26.0-linux/bin/lean}
H=${HISTORICAL_OLEANS:-$ROOT/../recovered-cache/unpacked/seven-2417/olean}
M=${MATHLIB_LEAN_PATH:-$(find "$ROOT/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)}
B=$(mktemp -d /tmp/d2722-replay-XXXXXX)
export LEAN_PATH="$B:$H:$M"
for f in C2417_C2424/G2420/PIND C2417_C2424/G2420/Collection C2553_C2560/D2554/DependentPack C2553_C2560/D2554/FormedPack C2561_C2568/D2562/RowVerifier C2537_C2544/R2537/NativeERSound2537 C2569_C2576/D2570/NativeDense C2577_C2584/D2578/NativeRange C2577_C2584/D2578/FormedNonRes C2625_C2632/D2626/PaidCircuit2626 C2625_C2632/D2626/PaidPrefix2626 C2625_C2632/D2626/CircuitCounting2626 C2633_C2640/D2634/SharedSelect2634 C2633_C2640/D2634/Packing2634 C2705_C2712/D2706/GuardedInverse2706; do
  (cd "$(dirname "$R/$f")" && "$L" -o "$B/$(basename "$f").olean" "$(basename "$f").lean") >&2
done
cd "$HERE"
for f in NaturalBarrier2722 ActualDensity2722 DeadKey2722 ZeroNative2722; do
  "$L" -o "$B/$f.olean" "$f.lean"
done
python controls.py
