#!/bin/bash
set -e
cd "$(dirname "$0")/../../../../.."
d=research/atg/continuation/C2457_C2464/A2462
export LEAN_PATH="$d:.replication/seven-2417/olean:.replication/mathlib4/.lake/build/lib/lean:$(find .replication/mathlib4/.lake/packages -path '*/.lake/build/lib/lean' | paste -sd:)"
L="$(pwd)/../toolchains/lean-4.26.0-linux/bin/lean"
"$L" "$d/LegalOnly.lean" -o "$d/LegalOnly.olean" > "$d/legal-only.log" 2>&1
"$L" "$d/NativePack2462.lean" -o "$d/NativePack2462.olean" > "$d/native-pack.log" 2>&1
"$L" "$d/NativeRows2462.lean" -o "$d/NativeRows2462.olean" > "$d/native-rows.log" 2>&1
"$L" "$d/PaidClock2462.lean" -o "$d/PaidClock2462.olean" > "$d/paid-clock.log" 2>&1
export LEAN_PATH="research/atg/continuation/C2433_C2440/A2438:research/atg/continuation/C2425_C2432/A2430:.replication/alias2418/olean:$LEAN_PATH"
"$L" "$d/UnaryNative2462.lean" -o "$d/UnaryNative2462.olean" > "$d/unary-native.log" 2>&1
