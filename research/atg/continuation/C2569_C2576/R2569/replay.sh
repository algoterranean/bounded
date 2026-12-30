#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}
CACHE=${ARCHIVE_LEAN_PATH:-/workspace/scratch/b5b7365c2bdb/recovered-cache/unpacked/seven-2417/olean}
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
cp ../../C2545_C2552/R2545/EFNative2545.lean ../../C2553_C2560/R2553/ArenaBridge2553.lean ../../C2561_C2568/R2561/{ByteCore2561,RawWidth2561,RecordSound2561,OriginalEq2561,FinalSound2561,OriginalSound2561}.lean "$tmp/"
cp HistoricalBridge2569.lean "$tmp/"
(cd "$tmp"; for f in EFNative2545 ArenaBridge2553 ByteCore2561 RawWidth2561 RecordSound2561 OriginalEq2561 FinalSound2561 OriginalSound2561 HistoricalBridge2569;do LEAN_PATH=".:$CACHE" "$LEAN" -o "$f.olean" "$f.lean";done)
LEAN_PATH="$tmp:$CACHE" "$LEAN" Controls2569.lean
