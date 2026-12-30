#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
D=research/atg/continuation/C2609_C2616/L2613; BASE=$PWD; R=$BASE/research/atg/continuation; P=$BASE/../recovered-cache/unpacked/seven-2417/olean; M=$(cat .replication/mathlib-restoration/lean-path.txt)
export LEAN_PATH="$BASE/$D:$R/C2601_C2608/L2605:$R/C2593_C2600/L2597:$R/C2585_C2592/L2589:$R/C2577_C2584/L2581:$R/C2569_C2576/L2573:$R/C2545_C2552/L2549:$R/C2537_C2544/L2541:$R/C2529_C2536/L2533:$R/C2521_C2528/L2525:$R/C2513_C2520/L2517:$P:$M"
../toolchains/lean-4.26.0-linux/bin/lean -o "$D/$1.olean" "$D/$1.lean"
