#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
BASE=$PWD; PATHS=""; ROOT=research/atg/continuation
for d in C2513_C2520/L2517 C2521_C2528/L2525 C2529_C2536/L2533 C2537_C2544/L2541 C2545_C2552/L2549; do PATHS="$BASE/$ROOT/$d:$PATHS"; done
export LEAN_PATH="$PATHS$BASE/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
LEAN=../toolchains/lean-4.26.0-linux/bin/lean
run(){ d=$1; shift; for m in "$@"; do echo "REPLAY $m"; "$LEAN" -o "$ROOT/$d/$m.olean" "$ROOT/$d/$m.lean"; done; }
run C2513_C2520/L2517 MarkedPA2517 SubPA2517 FullPA2517 ModelPA2517 MarkedModel2517 FullModel2517 CanonicalPA2517 LengthModel2517 LengthUnique2517 NamedNativePA2517
run C2521_C2528/L2525 PAAlgebra2525 PAOrder2525 PADivision2525 PAExpansion2525 PACong2525 PAChinese2525 PABetaCommon2525 PABetaFinal2525 PANative2525
run C2529_C2536/L2533 NativePA2533 MarkerPA2533 FiniteChoice2533 NativeCollection2533 ClockRoster2533
run C2537_C2544/L2541 ClockLocal2541 ClockExtract2541 Power2541 ClipPower2541 NamedPower2541 CapExists2541
run C2545_C2552/L2549 HalfShift2549 AppendBit2549 Comprehension2549 ClockPack2549 NamedEquiv2549 AlternativeD2549
