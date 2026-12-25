# Actual common-seed polynomial approximation (Cycle 1032)

Three new Mathlib Lean sources compiled pinned 4.26.0. All theorem and
construction dependencies printed in separate reports. No proof escape.
These are a genuine finite approximation theorem; not the final modular
circuit lower bound or resource-hull model.

* PolynomialApproxComposition: MvPolynomial evaluation after actual
  substitution equals evaluation on actual substituted inputs. Degree
  of substituted polynomial ≤ original totalDegree times common degree
  bound, by monomial support and degree of finite products/sums. Concrete
  finite gate tree with chosen local truth maps and actual seed-indexed
  local polynomials. If all local approximate polynomials are correct on
  TRUE child values, recursively the whole composed approximation is
  correct. Define badSeeds as union of local failure event and all child
  bad seeds. Exact finite union cardinal bound E times gate occurrence
  count, not probabilistic independence. At depth d and every own local
  degree≤L, common polynomial degree≤L^d for L≥1.

* ArbitraryFieldChecks: uniform coefficient-array sample space for any
  finite arity, independent of input. For a nonzero input choose a pivot
  index only in the counting proof: translate that coefficient by
  c/x_j to shift dot product by c. Exact equivalence between full
  coefficient space and dot-product value times zero-fiber, and repeated
  product form, gives failure count ×p^r=total sample count. Actual wide
  OR MvPolynomial 1-product(1-L_i^(p-1)), with degree≤r(p−1). Zero vector
  always correct, nonzero vector wrong iff all r dot products vanish.
  Unlike previous pivot-first version this handles arbitrary input
  support without changing sample distribution.

* BooleanFieldApprox: actual field truth maps for finite padded arity-K
  trees of constants, variable, NOT, OR, AND, MOD_p equality-to-residue.
  OR uses wide-OR polynomial, AND uses complement input/output, NOT
  degree-one exact, MOD_p equality uses exact Fermat indicator of sum
  minus residue, degree≤p−1. All approximate gates can reuse the SAME
  r×K coefficient array (no independence required by true-child union).
  At r>0 lower() has degree bound [r(p−1)]^depth. On each fixed true input
  actual error count ≤ (sample cardinal / p^r)·internalCount. Generic
  choose_seed uses finite double summation of cardinal filters, then
  averaging and integer cancellation. Final one_seed_network: on ANY
  finite set X of field inputs, ONE actual seed yields polynomial degree
  ≤[r(p−1)]^depth and error cardinal on X multiplied by p^r ≤ |X| times
  internal gate-occurrence count. Boolean inputs are the relevant subset;
  field truth maps are also defined for all field inputs.

Still open: internal representation of arbitrary DAG circuits and
explicit transport to padded finite trees with depth/size budget (ordinary
unfolding at fixed depth and finite arity, not checked here), modeling
any allowed small arbitrary gates as exact bounded-degree local polynomials,
term-family nonuniform circuit size/scale closure, opposite-prime MOD_q
approximate polynomial lower bound, and the concrete admitted hull and
native-target omission. No claim of completed Razborov–Smolensky theorem
or of new bounded-arithmetic separation.
