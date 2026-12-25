#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
lean --version
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
: "${NATIVE_DNF_BUILD_PATH:?Set NATIVE_DNF_BUILD_PATH to verified Cycle1048 interpreter modules and Cycle1049 root head trajectory modules, including pinned Mathlib}"
export LEAN_PATH="$tmp:$NATIVE_DNF_BUILD_PATH"
for a in PaperIIIInterpreterActualMode PaperIIIInterpreterActualRead PaperIIIInterpreterActualPut PaperIIIInterpreterValueCompletion PaperIIIInterpreterEndpoint PaperIIIInterpreterScaleMCVP PaperIIIInterpreterShortHost; do
  lean --root="$here" -o "$tmp/$a.olean" "$here/$a.lean"
done
