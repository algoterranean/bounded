#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-/workspace/scratch/b5b7365c2bdb/toolchains/lean-4.26.0-linux/bin/lean}
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
cp ../../C2545_C2552/R2545/EFNative2545.lean "$tmp/"
(cd "$tmp"; "$LEAN" -o EFNative2545.olean EFNative2545.lean)
LEAN_PATH="$tmp" "$LEAN" ArenaBridge2553.lean
