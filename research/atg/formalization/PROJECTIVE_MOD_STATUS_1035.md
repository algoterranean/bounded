# Actual all-field projective modular-prefix and rank-one linear section

Two freshly kernel compiled modules (19 named theorem declarations and 4 additionally printed proof-bearing definitions), pinned Lean 4.26.0 and Mathlib 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67. All axiom reports are the standard Lean foundations only. Minor lint warnings. These independent geometry proofs are self-authored by the auditor, not independent mathematical authorship of the two modules.

## Actual equations

For a genuine finite Boolean input (x:mathrm{Fin}(r)	omathrm{Bool}), target count modulus (q>0), distinguished homogeneous coordinate (t) and row coordinates (z_{i,a}) ((0le ile r,0le a<q)), use (z^2=t z), (tsum_a z_{i,a}=t^2), (z_{i,a}z_{i,b}=0) for distinct a,b, initial row (z_{0,a}=t) iff (a=0), and illegal adjacency products (z_{i,a}z_{i+1,b}=0) if (b
e(a+x_i)mod q). Initial linear homogeneous equations can be multiplied by t without altering nonzero solution locus. The actual field F is arbitrary, so q need not equal field characteristic. Pairwise product constraints are essential: a mere sum of idempotent row entries would not force unique row in small characteristic.

* ProjectiveModPrefix: actual nonzero homogeneous representative has t≠0 (all squares force all coordinates zero otherwise), each entry is 0/t, sum forces existence and cross terms force uniqueness, initial/adjacency force the genuine chronological Prefix. The reverse construction at arbitrary t≠0 is exact. Both entrywise and selected row round trips verified. ModLocal's actual supplied prefix word decodes to a genuine projective point with specified one-hot bits, and any actual point gives literal ModLocal prefix word of length (r+1)q+1, including marker. Standard existence for every ordinary input and q>0 is direct by legitimate finite prefix recurrence and choosing t=1. No field extension size or computational assumption necessary.
* ProjectiveModRankOne: actual nonzero symmetric matrix W indexed by Coord=Option(Fin(r+1)×Fin q), all 2×2 minors vanish, matrix versions of the same equations constrain the second Veronese coordinates linearly. A zero W_tt forces all W_ta=0 by minor squares, then all diagonal and all off-diagonal entries zero, contradiction. Actual chart-column factorization W_tt W_ab=W_ta W_tb requires no square-root assumption on field. The chart column gives a homogeneous point; direct outer product conversely gives actual symmetric matrix satisfying every linear constraint and minor. Hence actual rank-one matrix ⇔ actual homogeneous representative ⇔ actual prefix. Coordinate dimension ((r+1)q+1), matrix coordinate count square. Upon normalization W/W_tt, field point is in ordinary t=1 chart. In F2 chart coefficient t=1 is already forced. This is proof of actual rank-one linear-section representation of the existing standard modular trace, not a complexity or projective intersection result by mere dimension count.

The separate root literal V0 matrix certificate is needed for independence in the actual arithmetic calculus; these modules are ordinary algebraic mathematics and exact supplied-witness conversion. No automatic transfer to general rank-one polynomial system totality without explicit compiler/axiom hypotheses. No conventional P≠NP endpoint.

Reproduce from the restored pinned Mathlib checkout with LEAN_PATH containing core-compiled PaperIIITrace, PaperI, TwoSortedSemantics, PaperINativeFormula, PaperIIIModSyntax:
```
lake env lean --root="FORMALIZATION" -o "BUILD/ProjectiveModPrefix.olean" "FORMALIZATION/ProjectiveModPrefix.lean"
lake env lean --root="FORMALIZATION" -o "BUILD/ProjectiveModRankOne.olean" "FORMALIZATION/ProjectiveModRankOne.lean"
```

SHA256:
d29e9acc5fa09af5a34d7611f2a2b3a2fc7bad9d529ca513f421458ae662efd0  ProjectiveModPrefix.lean
26ed21cbf627c1977cf099df77ac23b0be7789680641b2d0daddef02c600940f  ProjectiveModRankOne.lean
