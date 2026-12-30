#!/usr/bin/env bash
set -euo pipefail
B=$PWD; C="$B/research/atg/continuation"; D="$C/C2969_C2976/A2974"
H="$B/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
T=${A2974_OLEAN:-/tmp/a2974-olean}
mkdir -p "$T"
export LEAN_PATH="$T:$H:$M"
LEAN="$B/../toolchains/lean-4.26.0-linux/bin/lean"
replay() { local f=$1 n; n=$(basename "$f" .lean); if [ ! -s "$T/$n.olean" ]; then "$LEAN" -j1 -o "$T/$n.olean" "$f" >"$T/$n.log" 2>&1 || { cat "$T/$n.log"; return 1; }; fi; }
for p in C2921_C2928/A2926/LinearReverse2926 C2929_C2936/A2934/Dynamic2934 C2937_C2944/A2942/PhysicalGrow2942 C2945_C2952/A2950/Widen2950; do replay "$C/$p.lean"; done
for n in Index2958 GenericDispatcher2958 NativeGeneric2958 Sweeps2958 Boundaries2958 PhysicalResume2958 Row2958 Online2958; do replay "$C/C2953_C2960/A2958/$n.lean"; done
for n in Code2966 SameDense2966 Trace2966 Packet2966 Bridge2966; do replay "$C/C2961_C2968/A2966/$n.lean"; done
for n in "$@"; do replay "$D/$n.lean"; cat "$T/$n.log"; done
