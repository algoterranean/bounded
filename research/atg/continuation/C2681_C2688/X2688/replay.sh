#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=$PWD/research/atg/continuation/C2681_C2688; X=$D/X2688
L=$PWD/../toolchains/lean-4.26.0-linux/bin/lean
H=$PWD/../recovered-cache/unpacked/seven-2417/olean
T=$(mktemp -d)
export LEAN_PATH="$T:$H"
run(){ local role=$1 mod=$2; shift 2; "$L" -j1 "$@" "$D/$role/$mod.lean" > "$X/$role-$mod.log" 2>&1; }
case "$1" in
ROOT) run ROOT2687 Restriction2687; python "$D/ROOT2687/restrict_er.py" > "$X/ROOT2687-controls.log";;
G) run G2684 Affine2684; run G2684 Parity2684; run G2684 Periodic2684 -o "$T/Periodic2684.olean"; run G2684 Convolve2684; python "$D/G2684/controls.py" > "$X/G2684-controls.log";;
D) run D2682 UpperCascade2682; run D2682 ReverseOr2682; python "$D/D2682/controls.py" > "$X/D2682-controls.log";;
A) run A2686 GateKernel; run A2686 IndexedGuard; python "$D/A2686/controls.py" > "$X/A2686-controls.log";;
esac
