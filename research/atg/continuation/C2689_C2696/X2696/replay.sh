#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=$PWD/research/atg/continuation/C2689_C2696; X=$D/X2696
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
MP=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
T=$(mktemp -d); export LEAN_PATH="$T:$H:$MP"
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
run(){ local r=$1 f=$2; shift 2; "$L" -j1 "$@" "$D/$r/$f.lean" > "$X/$r-$f.log" 2>&1; }
case "$1" in
ROOT) run ROOT2695 Census2695; python "$D/ROOT2695/controls.py" > "$X/ROOT2695-controls.log";;
D) run D2690 PrefixMajority2690; run D2690 Triangular3; python "$D/D2690/controls.py" > "$X/D2690-controls.log"; python "$D/D2690/ordered_control.py" > "$X/D2690-ordered.log";;
G) run G2692 MarkedPeriod2692; run G2692 Descriptor2692; run G2692 CarryJump2692; python "$D/G2692/controls.py" > "$X/G2692-controls.log";;
A) run A2694 PaidMenu; "$L" -j1 -o "$T/IndexedGuard.olean" "$PWD/research/atg/continuation/C2681_C2688/A2686/IndexedGuard.lean" > "$X/A2694-prior.log" 2>&1; run A2694 RawGuard -o "$T/RawGuard.olean"; run A2694 CrossCodec; python "$D/A2694/controls.py" > "$X/A2694-controls.log"; python "$D/A2694/cross_codec.py" > "$X/A2694-cross.log";;
esac
