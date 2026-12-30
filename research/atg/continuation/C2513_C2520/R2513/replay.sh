#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
REC=../../recovery_20261230/R
TMP=$(mktemp -d);trap 'rm -rf "$TMP"' EXIT
for f in p2_weighted p3_weighted composition_k2 p2_power_k3 p3_power_k3 merged_chain direct_chain; do
 python "$REC/check_er.py" "$f.er.json" "$TMP/$f.expanded.er.json"
 python "$REC/check_er.py" --expanded "$f.expanded.er.json"
done
python "$REC/check_er.py" merged_chain.er.json.identity.json "$TMP/merged.identity.expanded.er.json"
python "$REC/check_er.py" --expanded merged_chain.identity.expanded.er.json
python replay_ring.py p2_weighted.er.json.ring.json 81 "$TMP/p2.er.json"
python "$REC/check_er.py" "$TMP/p2.er.json"
python replay_ring.py p3_power_k3.er.json.ring.json 729 "$TMP/p3.er.json"
python "$REC/check_er.py" "$TMP/p3.er.json"
python audit_dependencies.py merged_chain.er.json.identity.json merged_chain.er.json composition_k2.er.json
