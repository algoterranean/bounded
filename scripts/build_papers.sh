#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:-$root/.replication/papers}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cd "$root/research/atg/manuscripts"
# TeX Live 2026 protects \label in TikZ foreach loops. Use a local
# compatibility copy, preserving every committed archival TeX source.
python3 - "$root/papers" "$out" <<'PY'
from pathlib import Path
import sys
src, dst = map(Path, sys.argv[1:3])
for f in sorted(src.glob("*.tex")):
    contents = f.read_text()
    if "PAPER_III_" in f.name:
        old = r"\foreach \x/\y/\label in "
        assert contents.count(old) == 1
        contents = contents.replace(old, r"\foreach \x/\y/\cellText in ")
        contents = contents.replace(r"at (\x,\y){\label};}", r"at (\x,\y){\cellText};}")
    (dst/f.name).write_text(contents)
PY
for f in "$out"/PAPER_*.tex; do
    for pass in 1 2; do
        pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" "$f" > "$out/$(basename "$f" .tex).build-$pass.log" 2>&1
    done
    echo "Built $out/$(basename "$f" .tex).pdf"
done
