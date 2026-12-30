#!/usr/bin/env bash
# First arg clean original checkout; second optional Lean 4.37 bin directory.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?provide exact candidate checkout}"
if [ "$#" -ge 2 ]; then export PATH="$2:$PATH"; fi
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
lean --version | grep '4.37.0'
lake exe cache get FeasibleLowerBounds.Oliveira
lake build FeasibleLowerBounds.OliveiraClique FeasibleLowerBounds.Oliveira
for f in ReductAudit2633 StandardAudit2633 OriginalDerivationAudit2641; do
  lake env lean "$HERE/$f.lean"
done
for f in BinaryBridgeAudit2633 WideBridgeAudit2633; do
  if [ -f "$HERE/$f.lean" ]; then
    lake env lean "$HERE/$f.lean"
  else
    lake env lean "$HERE/pending/$f.lean"
  fi
done
