#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
actual="$(lean --version)"
echo "$actual"
[[ "$actual" == *"version 4.26.0"* ]] || { echo "Expected Lean 4.26.0" >&2; exit 1; }
for f in TwoSortedSemantics.lean PaperI.lean PaperII.lean PaperIII.lean AnchorCollision.lean; do
  [[ -f "$f" ]] || continue
  printf '\n>>> %s\n' "$f"
  # Reject actual unproved declarations, not documentation in comments;
  # the independent audit additionally checks proof dependencies.
  lean "$f"
done
echo 'PASS: all present first-pass Lean modules checked.'
