#!/bin/bash
set -euo pipefail
B=$(git rev-parse --show-toplevel)
D=$(cd "$(dirname "$0")" && pwd)
for n in Greedy2899 OracleCompletion2899; do
 "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1
 grep -E 'depends on axioms|does not depend on any axioms' "$D/$n.log"
done
