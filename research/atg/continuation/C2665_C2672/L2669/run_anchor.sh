#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=research/atg/continuation/C2665_C2672/L2669
C=research/atg/continuation/C2641_C2648/L2645
L=research/atg/continuation/C2649_C2656/L2653
export LEAN_PATH="$PWD/$D:$PWD/$L:$PWD/$C:$PWD/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
../toolchains/lean-4.26.0-linux/bin/lean -j1 -o "$D/UnsatAnchor2669.olean" "$D/UnsatAnchor2669.lean"
