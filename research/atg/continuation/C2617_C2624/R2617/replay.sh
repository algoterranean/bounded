#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
ROOT=$PWD/research/atg/continuation
P=$ROOT/C2617_C2624/R2617
CACHE=$(mktemp -d)
trap 'rm -rf "$CACHE"' EXIT
export LEAN_PATH="$CACHE:$ROOT/C2513_C2520/L2517:$ROOT/C2521_C2528/L2525:$PWD/../recovered-cache/unpacked/seven-2417/olean:$(cat .replication/mathlib-restoration/lean-path.txt)"
L=../toolchains/lean-4.26.0-linux/bin/lean
build() { local d=$1; shift; for f in "$@"; do "$L" -o "$CACHE/$f.olean" "$ROOT/$d/$f.lean"; done; }
build C2577_C2584/R2577 PAValuation2577
build C2545_C2552/R2545 EFNative2545
build C2585_C2592/R2585 ArenaVal2585 ArenaPat2585 ArenaProof2585
build C2601_C2608/R2601 HalfLocal2601 BitLocal2601 Payload2601 PayloadUnique2601 WireNat2601 WireLit2601 ArenaRows2601
build C2609_C2616/R2609 ArenaWire2609 ArenaHist2609 ArenaProject2609 RowUnique2609 Meta2609 ArenaCheck2609 MetaUnique2609 ArenaDecode2609
build C2617_C2624/R2617 Pattern2617 RecordWire2617 Inference2617 Extension2617 Terminal2617
