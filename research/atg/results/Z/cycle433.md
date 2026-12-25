# Z433 — signed affine allocation grid, determinant, corners and mismatch count

**Status: Lean-checked exact finite integer/cardinality lemmas for
G423/D416.** They validate the algebraic and counting steps once actual
guarded source replay records supply the forms. No generic existence of
such records, replay correctness, or original D coverage is asserted.

In `proofs/LatticeIncidence.lean`, define the signed integer affine
form (F(z,a,b;i,j)=z+ai+bj). The two terminal forms are
[
H(i,j)=h_0+ai+bj,quad E(i,j)=e_0+ci+dj,
quad Delta=ad-bc.
]

* `adjugate_first`, `adjugate_second` prove both signed integer
  adjugate identities using explicit distributivity and associative/
  commutative multiplication. `determinant_injective` then proves
  that equality of both terminal coordinates implies (i=i'),
  (j=j') whenever (Delta
e0): the two adjugate equations force
  (Delta(i-i')=Delta(j-j')=0), and cancellation in the integers
  concludes equality.
* `corners_upper` and `corners_lower` prove that testing a scalar
  affine bound at the four corners of ([0,I]\times[0,J]) suffices
  throughout the rectangular domain, including arbitrary signed
  coefficients. They use signed multiplication monotonicity and
  sign-specific extrema, not a special nonnegative-slope assumption.
  This applies separately to each copy-count coordinate and to the
  fixed-width terminal time upper test.
* `grid` is an actual duplicate-free finite enumeration of every
  pair (0le ile I,0le jle J), using Z361's mixed-radix inverse.
  Its exact cardinality ((I+1)(J+1)) is checked.
* `match_count_rows` and `match_count_cols` prove, via exact
  cancellation and restricted finite injection, that the affine
  equality (E(i,j)=m) admits at most (I+1) points when (d
e0),
  and at most (J+1) when (c
e0).
  Nonzero determinant ensures at least one of these slope tests
  applies. `mismatch_grid_bound` therefore proves
  [
  (I+1)(J+1)le
  #{(i,j):E(i,j)
e m}+max(I+1,J+1).
  ]
  The proof is an actual filter-partition and subset count, not a
  premise about the exceptional line's cardinality.
* `word_injective` composes determinant injection with the explicit
  assumption that equal translated raw words have equal genuine
  terminal pairs at the common checked clock. This is the determinism
  obligation in G423, not an assumption that the words are already
  distinct. `distinct_miss_words` proves that the finite wrong-length
  output sublist translated to raw words has no duplicates, has the
  above lower count, and every element is represented by a point
  whose eventual emitted length differs from the target.

For G423 take (a=H\cdot v,b=H\cdot w,c=E\cdot v,d=E\cdot w)
from the two equal-width exchange directions. The external width
lattice conditions (g\cdot v=g\cdot w=0) fix common raw width;
the four-corner duration test uses the supplied fixed (Q(n')).
Checked actual replay, retained positivity/max name, correct terminal
post-row position, actual emitted counts, and freezing/determinism
justify interpreting these exact integer forms as the real machine
history data. They are not mechanized in this file. Under an accepting
verdict the mismatching observed lengths are actual failure witnesses
only after those native checks; a rejecting verdict has a separate
all-grid failure argument. No claim is made that arbitrary fixed-D
replies admit the guard or that counts alone produce native traces.

Checked Lean 4.26.0 / Std importing Z361:
```sh
mkdir -p /tmp/atg-lean433
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean433/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean433 "$L" research/atg/proofs/LatticeIncidence.lean
```
Exit 0. Determinant and corner lemmas report `[propext, Quot.sound]`;
mismatch count and distinct-word theorem report
`[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms.
