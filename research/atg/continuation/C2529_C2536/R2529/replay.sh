#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
old=../../recovery_20261230/R
python controls.py
for n in m3 m8 residual baseline_m3 baseline_m8;do
  gzip -dc "$n.er.json.gz" > "$tmp/$n.json"
  gzip -dc "$n.er.json.expanded.gz" > "$tmp/$n.expanded"
  python bind_raw.py "$tmp/$n.json"
  python "$old/check_er.py" "$tmp/$n.json" "$tmp/$n.fresh.expanded"
  cmp "$tmp/$n.expanded" "$tmp/$n.fresh.expanded"
  python "$old/check_er.py" --expanded "$tmp/$n.expanded"
done
