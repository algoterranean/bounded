#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../../../../.." && pwd)"
work="$(dirname "$repo")"
L="${LEAN:-$work/toolchains/lean-4.26.0-linux/bin/lean}"
b="$(mktemp -d)";trap 'rm -rf "$b"' EXIT
cd "$work"
"$L" -o "$b/PaperI.olean" "$repo/research/atg/formalization/PaperI.lean"
LEAN_PATH="$b" "$L" "$here/FixedTrace.lean"
python "$here/fixed_trie.py"
