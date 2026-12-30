#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in Majorants CheckArithmetic CheckHelpers NormalCheck PackCheck CompilerReduction LengthBound MarkedOutput MarkedList; do
  ./runone.sh "$name"
done
if grep -q 'sorryAx\|error:' *.log; then echo 'unexpected failure'; exit 1; fi
