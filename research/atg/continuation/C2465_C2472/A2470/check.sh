#!/bin/bash
set -e
cd "$(dirname "$0")/../../../../.."
d=research/atg/continuation/C2465_C2472/A2470
export LEAN_PATH="$d:research/atg/continuation/C2457_C2464/A2462:.replication/seven-2417/olean:.replication/mathlib4/.lake/build/lib/lean:$(find .replication/mathlib4/.lake/packages -path '*/.lake/build/lib/lean' | paste -sd:)"
"$(pwd)/../toolchains/lean-4.26.0-linux/bin/lean" "$d/PaidClockBody2470.lean" -o "$d/PaidClockBody2470.olean" > "$d/paid-body.log" 2>&1
"$(pwd)/../toolchains/lean-4.26.0-linux/bin/lean" "$d/PaidClockContext2470.lean" -o "$d/PaidClockContext2470.olean" > "$d/context-clock.log" 2>&1
bash research/atg/continuation/C2465_C2472/ROOT2471/check.sh "$d/ActualPaidClock2471.lean" -o "$d/ActualPaidClock2471.olean" > "$d/actual-clock.log" 2>&1
