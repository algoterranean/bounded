#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=research/atg/continuation/C2569_C2576/L2573; BASE=$PWD; P=$BASE/../recovered-cache/unpacked/seven-2417/olean; M=$(cat .replication/mathlib-restoration/lean-path.txt)
export LEAN_PATH="$BASE/$D:$BASE/research/atg/continuation/C2561_C2568/L2565:$BASE/research/atg/continuation/C2553_C2560/L2557:$BASE/research/atg/continuation/C2545_C2552/L2549:$BASE/research/atg/continuation/C2537_C2544/L2541:$BASE/research/atg/continuation/C2529_C2536/L2533:$BASE/research/atg/continuation/C2521_C2528/L2525:$BASE/research/atg/continuation/C2513_C2520/L2517:$P:$M"
../toolchains/lean-4.26.0-linux/bin/lean -o "$D/$1.olean" "$D/$1.lean"
