#!/usr/bin/env bash
# Run with first argument exact candidate checkout; second optional Lean path.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "${1:?provide clean candidate checkout at 9dcae619}"
test "$(git rev-parse HEAD)" = 9dcae6190db06a0a02c00733ce833d3fbb44f746
test -z "$(git status --porcelain)"
if [ "$#" -ge 2 ]; then export PATH="$2:$PATH"; fi
lean --version | grep 'version 4.37.0'
lake build FeasibleLowerBounds
for name in TheoryAudit2633 ModelRefuterAudit2633; do
    lake env lean "$HERE/$name.lean"
done
for name in StandardAudit2633 ReductAudit2633 BinaryBridgeAudit2633 WideBridgeAudit2633; do
    lake env lean "$HERE/pending/$name.lean"
done
lake env lean Audit.lean
lake env lean OliveiraSmoke.lean
