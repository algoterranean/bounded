#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
REC=../recovery_20261230/R
gzip -dc R2521/p2_charge.er.json.gz > "$T/p2.er.json"
gzip -dc R2521/p2_charge.expanded.er.json.gz > "$T/p2.expanded.er.json"
python "$REC/check_er.py" "$T/p2.er.json"
python "$REC/check_er.py" --expanded "$T/p2.expanded.er.json"
