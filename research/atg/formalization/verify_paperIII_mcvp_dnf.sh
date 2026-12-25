#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# This suite uses the existing verified TV0ActualMCVP and its complete dependency
# closure (including Mathlib). Pass an independently rebuilt fixture's LEAN_PATH.
: "${MCVP_BUILD_PATH:?Set MCVP_BUILD_PATH to the TV0ActualMCVP dependency fixture and Mathlib paths}"
export LEAN_PATH="$tmp:$MCVP_BUILD_PATH"
for a in PaperIIIMCVPDNF PaperIIIMCVPDNFWires PaperIIIMCVPDNFIteration PaperIIIMCVPNand PaperIIIMCVPNandRows PaperIIIMCVPNandLiteral; do
  lean --root="$here" -o "$tmp/$a.olean" "$here/$a.lean"
done
