#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.."; pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --root="$here" -o "$tmp/PaperI.olean" "$here/PaperI.lean"
lean --root="$here" -o "$tmp/PaperIIITrace.olean" "$here/PaperIIITrace.lean"
LEAN_PATH="$tmp" lean --root="$here" -o "$tmp/PaperIIINative.olean" "$here/PaperIIINative.lean"
LEAN_PATH="$tmp" lean "$here/PaperIIIMarked.lean"
