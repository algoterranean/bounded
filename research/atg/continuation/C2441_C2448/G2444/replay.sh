#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in TupleWords Projection TraceQuery RowQuery ValuationLift ValuationList ValuationAddresses LocalStackLaw ValuationBridge StrictAssembly; do
  ./runone.sh "$name"
done
if grep -q 'sorryAx\|error:' *.log; then echo 'unexpected failure'; exit 1; fi
