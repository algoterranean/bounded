#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=$PWD/research/atg/continuation/C2657_C2664
X=$D/X2664
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
C=$PWD/research/atg/continuation/C2641_C2648
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
M=$(cat .replication/mathlib-restoration/lean-path.txt)
T=$(mktemp -d)
export LEAN_PATH="$T:$H:$M"
run() { local r=$1 f=$2; shift 2; "$L" -j1 "$@" "$D/$r/$f.lean" > "$X/$r-$f.log" 2>&1; }
case "$1" in
ROOT) run ROOT2663 AnchorClosure2663; python "$D/ROOT2663/controls.py" > "$X/ROOT2663-controls.log";;
D) for f in ModularStrip2658 NativeStraight2658 QuotientBit2658 SignedGap2658 SparseGeom2658; do run D2658 "$f"; done; python "$D/D2658/controls.py" > "$X/D2658-controls.log"; python "$D/D2658/closure_controls.py" > "$X/D2658-closure_controls.log";;
G) 
 "$L" -j1 -o "$T/BitArith2642.olean" "$C/D2642/BitArith2642.lean" > "$X/G2660-prior-bit.log" 2>&1
 "$L" -j1 -o "$T/CarryExist2642.olean" "$C/D2642/CarryExist2642.lean" > "$X/G2660-prior-carry.log" 2>&1
 run G2660 Coordinate2660 -o "$T/Coordinate2660.olean"
 run G2660 Leaves2660 -o "$T/Leaves2660.olean"
 run G2660 Native2660
 run G2660 Budget2660
 python "$D/G2660/controls.py" > "$X/G2660-controls.log";;
A) run A2662 Quantifiers; run A2662 ResidualProjection; python "$D/A2662/controls.py" > "$X/A2662-controls.log";;
L) export LEAN_PATH="$T:$PWD/research/atg/continuation/C2649_C2656/L2653:$C/L2645:$H:$M"
 run L2661 Separator2661 -o "$T/Separator2661.olean"
 run L2661 GuardCompact2661 -o "$T/GuardCompact2661.olean"
 run L2661 KreiselBound2661;;
esac
