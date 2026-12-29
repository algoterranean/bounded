#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# A2454 PhysicalSelectorFamily imports QueryPhysical; initial pass builds
# the exact serializer, then replay A2454 selector family, then the final
# physical assembly (requires prior root and L parser/selector oleans).
for name in ClauseWriter Layout Serializer QueryPhysical; do ./runone.sh "$name"; done
(cd ../A2454 && ./check.sh -o PhysicalSelectorFamily2454.olean PhysicalSelectorFamily2454.lean)
for name in PhysicalAdapter FinalCook; do ./runone.sh "$name"; done
if grep -q 'sorryAx\|error:' *.log; then echo 'unexpected failure'; exit 1; fi
