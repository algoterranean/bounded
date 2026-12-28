# Reproduce C1110–C1112
All files in this checkpoint are private research artifacts. The note is an external mathematical argument, not a fully verified formalization of bounded arithmetic.
- Verify the top-level checksum manifest using `sha256sum -c SHA256SUMS.txt`.
- With Lean 4.26.0 on PATH, for each `c1110/*.lean c1111/*.lean c1112/*.lean` run `lean <file>`. These standalone core Lean files require no mathlib. The 28 printed axiom reports use only standard Lean logical axioms; no sorryAx. The initial C1111 source has a non-blocking unused variable warning.
- Run the three Python `check_*.py` files (Python 3, standard library only).
- Build the note with `cd c1112 && tectonic -X compile Equal_Power_Deductive_Frontiers.tex` (or standard LaTeX run twice). Citation hyperlinks and 8-page PDF inspected; 8 distinct external URI targets.
- The accompanying C1110, C1111 and C1112 checks and audit documents capture exact scope. The mathematical hypotheses, recursion-theoretic proofs and native syntactic translation are not themselves Lean-generated proofs.
