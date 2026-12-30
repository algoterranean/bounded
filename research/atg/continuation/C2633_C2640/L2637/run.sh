#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
B=$PWD; R=$B/research/atg/continuation
export LEAN_PATH="$R/C2633_C2640/L2637:$R/C2625_C2632/L2629:$R/C2617_C2624/L2621:$R/C2609_C2616/L2613:$R/C2593_C2600/L2597:$R/C2585_C2592/L2589:$R/C2577_C2584/L2581:$R/C2569_C2576/L2573:$R/C2545_C2552/L2549:$R/C2537_C2544/L2541:$R/C2529_C2536/L2533:$R/C2521_C2528/L2525:$R/C2513_C2520/L2517:$B/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
L=../toolchains/lean-4.26.0-linux/bin/lean
"$L" -o "$R/C2633_C2640/L2637/$1.olean" "$R/C2633_C2640/L2637/$1.lean"
