#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
cp ../../C2545_C2552/R2545/EFNative2545.lean "$tmp/"
cp ../../C2553_C2560/R2553/ArenaBridge2553.lean "$tmp/"
cp ByteCore2561.lean RawWidth2561.lean RecordSound2561.lean OriginalEq2561.lean FinalSound2561.lean "$tmp/"
(cd "$tmp"; for f in EFNative2545 ArenaBridge2553 ByteCore2561 RawWidth2561 RecordSound2561 OriginalEq2561 FinalSound2561;do LEAN_PATH=. "$LEAN" -o "$f.olean" "$f.lean";done)
LEAN_PATH="$tmp" "$LEAN" OriginalSound2561.lean
LEAN_PATH="$tmp" "$LEAN" Controls2561.lean
