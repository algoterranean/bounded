#!/bin/bash
set -euo pipefail
B=$PWD
D=$B/research/atg/continuation/C2673_C2680/L2677
L=$B/research/atg/continuation/C2665_C2672/L2669
C=$B/research/atg/continuation/C2641_C2648/L2645
H=$B/../recovered-cache/unpacked/seven-2417/olean
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
export LEAN_PATH="$D:$L:$C:$H:$B/../L2669-kernel-oleans:$MP"
for n in ProofCode2677 ProofComplete2677 NumericChecker2677 PairPR2677 SubstitutionDepth2677; do
  "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/$n.olean" "$D/$n.lean"
done
