#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$(cd ../../../.. && pwd)"
lean="${LEAN_BIN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
mkdir -p "$tmp/PNP/Meta"
for n in PATerms PATermCoding PAFormulaSyntax PADKernel PADCode PADSound PADefinability PABeta PACourse; do
  (cd "$repo"; "$lean" -o "$tmp/PNP/Meta/$n.olean" "PNP/Meta/$n.lean")
done
for n in TwoSortedSemantics TwoSortedProof; do
  (cd "$repo/research/atg/formalization"; "$lean" -o "$tmp/$n.olean" "$n.lean")
done
for n in MarkedPA2517 SubPA2517 FullPA2517 CanonicalPA2517 ModelPA2517 MarkedModel2517 FullModel2517 LengthModel2517 LengthUnique2517; do
  echo "=== L2517/$n.lean ==="
  "$lean" -o "$tmp/$n.olean" "L2517/$n.lean"
done
# NamedNativePA2517 import blocked, not counted as theorem replay.
