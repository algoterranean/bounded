#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=research/atg/continuation/C2641_C2648/L2645
# Pure arithmetic exact source replay deliberately has no Mathlib dependency.
export LEAN_PATH="$PWD/$D:$PWD/../recovered-cache/unpacked/seven-2417/olean"
../toolchains/lean-4.26.0-linux/bin/lean -j1 -o "$D/$1.olean" "$D/$1.lean"
