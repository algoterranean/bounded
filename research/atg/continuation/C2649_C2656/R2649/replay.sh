#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?provide exact original candidate checkout}"
if [ "$#" -ge 2 ]; then export PATH="$2:$PATH"; fi
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
lean --version | grep '4.37.0'
lake exe cache get FeasibleLowerBounds.Oliveira
lake build FeasibleLowerBounds.OliveiraClique FeasibleLowerBounds.Oliveira
lake build FeasibleLowerBounds
for f in BinaryBridgeAudit2633 WideDirectAudit2649 WideBridgeAudit2633; do
  lake env lean "$HERE/$f.lean"
done
lake env lean Audit.lean
lake env lean OliveiraSmoke.lean
