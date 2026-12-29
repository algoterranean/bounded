#!/usr/bin/env bash
set -e
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../.." && pwd)
root=$(dirname "$repo")
old="$repo/research/atg/continuation/C2425_C2432/A2430"
export LEAN_PATH="$here:$old:$repo/.replication/seven-syntax/olean:$repo/.replication/seven-2417/olean:$repo/.replication/mathlib4/.lake/build/lib/lean"
while IFS= read -r p; do LEAN_PATH="$LEAN_PATH:$p"; done < <(find "$repo/.replication/mathlib4/.lake/packages" -path '*/build/lib/lean' -type d)
"$root/toolchains/lean-4.26.0-linux/bin/lean" "$@"
