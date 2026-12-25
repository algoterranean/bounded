# Actual finite root-of-unity field, binomial tail, and residue-character bridge

Four modules, all checked pinned Lean4.26 Mathlib. The field extension
and weighted indicator theorem do not assume a primitive-root oracle.
* PrimeCharacterField (14 declarations): irreducible factor of genuine
  geometric sum over ZMod p, actual degree q−1 of sum, factor degree in
  1..q−1. AdjoinRoot field of cardinal p^factorDegree, actual characteristic
  p, root w with order q for p≠q, nonzero and not 1. Powers reduce modulo q,
  and equality to any residue exponent j<q iff n%q=j.
* CentralBinomialBounds (7): integer squared all-binomial bound
  (N/2+1)*C(N,k)^2≤(2^N)^2, exact symmetric disjoint tail deficit
  2^N≤2*tailDim N s+(N−2s−1)*C(N,N/2) when 2s+1≤N.
  Therefore if 16*(N−2s−1)^2≤N/2+1, then 3*2^N≤8*tailDim N s.
  No appeal to asymptotic Stirling.
* ResidueCharacterApprox (7): combine actual q residue indicator
  approximants by coefficient-map into the actual finite root field
  and weighted sum ∑ w^j P_j. Checked degree bound without increase
  and errors contained in finite union of individual indicator errors.
  Exact character equality when all q indicator approximants correct.
  Using actual BooleanCharacterError.character_error_card and exact
  lowIndex_card, total sum of indicator error sizes≥tailDim N s when
  d+2s<N; under the central-width bound, 8 times total error size≥3*2^N.
  No separate assumption of independence/basis.
* ShiftedResidueBits (4): exact modular shift t=(q−j)%q (j<q), fixed
  genuine q-bit suffix consisting of t ones and remaining zeros.
  Actual suffix cardinal and all input padded weights, exact zero-residue
  equivalence to original residue j, no semantic shift or special
  input-dependent suffix. The last remaining circuit-level link is
  explicit gate substitution of fixed suffix constants into a given
  padded zero-residue circuit, and transport of previous one_seed_network
  to all Boolean inputs with a shared polynomial resource bound.
  This is ordinary finite proof work, not yet a full internal
  resource-hull lower or an unconditional SAT endpoint.
