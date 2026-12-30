# Tool / source replay

- Public repository: https://github.com/algoterranean/bounded, exact archived commit a43302e52ce6fe3a8eaac525bddbfa85df1fcf55, source-only clone.
- Pinned Lean 4.26.0 (d8204c9fd894f91bbb2cdfec5912ec8196fd8562) official Linux release restored; Python 3.12.16 and pdflatex available.
- `python3 replay-portable1093.py --check`: 2226 audited ATG + 516 exact PNP sources, 16378 recorded named declarations, 108 direct Mathlib imports. This is an archive-integrity check, not fresh kernel checking of all 2742 modules.
- C1194 `Checks.lean` replay with pinned Lean returned zero; see `replay/C1194-replay.log`. It checks the scheduler’s finite symbolic lemmas, not B8's full nonprovability proof.
- Original `MASTER_CLAIMS.csv`, claim template and roles recovered. New loop claims must have IDs, dependencies, assumptions, conclusions, proof files, status and audits, with separate fields for mathematical arguments and Lean support.
- C1185 `MixedPLS.lean` replay also exited 0, with its eight printed theorem axiom records in `replay/C1185-replay.log`; still not the arbitrary-model native compiler proof.
