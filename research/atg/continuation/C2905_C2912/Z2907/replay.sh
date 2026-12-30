#!/bin/bash
set -euo pipefail
B=$(git rev-parse --show-toplevel)
D=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$B/../recovered-cache/unpacked/seven-2417/olean"
"$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/ExternalUB2907.olean" "$D/ExternalUB2907.lean" > "$D/ExternalUB2907.log" 2>&1
grep -E 'depends on axioms|does not depend on any axioms' "$D/ExternalUB2907.log"
