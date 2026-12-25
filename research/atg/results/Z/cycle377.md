# Z377 — Exact binomial containment ratio and switching probability (Lean)

**Status: Lean-checked finite enumeration and exact numerical endgame.**
Combines the arithmetic target of Z369 with E316's containment ratio,
without assuming the desired ratio, probability inequality, or positivity
of the denominator. The E316 geometric counting premises remain open in
Lean.

In `proofs/BinomialRatio.lean`, choose(n,k) is defined by the usual Pascal recurrence (including zero for out-of-range choices). The actual subset enumeration subsets(n,k) uses strictly descending lists of natural numbers below n. Its length is formally proved equal to binom(n,k), membership is proved equivalent to being a strictly descending bounded list of length k, and its outer enumeration is proved duplicate-free. Thus the binomial count refers to actual canonical finite subsets rather than an arbitrary abstract symbol. Its positivity for k≤n is independently established.

The pointed-subset identity

    (k+1) binom(n+1,k+1) = (n+1) binom(n,k)

is proved directly by Pascal induction. The shifted cross-product N(ℓ−i)≤ℓ(N−i) for ℓ≤N and the pointed identity then prove by induction

    N^s binom(N−s,ℓ−s) ≤ ℓ^s binom(N,ℓ),    0≤s≤ℓ≤N,

with no division or real-number approximation. The theorem is binomial_ratio. This is exactly the containment probability for a uniform fixed-size free-path subset and any fixed set of s distinct paths (taking the latter count by identification with the complement of those s chosen paths).

The combined theorem switching_probability assumes the scaled incidence premise

    B binom(N,ℓ) ≤ 2ℓ^(rs) R C^s binom(N−s,ℓ−s),

where B is the number of bad restrictions, R the total number, and C the per-recovered-path advice charge. This is the numerical form obtained from Z369 once one has proved the E316-specific graph and advice enumeration conditions. The theorem derives

    B N^s ≤ 2R (C ℓ^(r+1))^s.

For positive N,R, this reads B/R≤2(C ℓ^(r+1)/N)^s, precisely the desired dependence; choose C=C₁ J r (2k)^r and absorb the initial 2 into the per-path constant when s≥1.

Not yet verified here: a formal bijection for restrictions and full paths,
the actual path extension and decoding combinatorics supplying Z369's
hypotheses and the number (C^s) of advice slots, the arbitrary-graph
containment identification, or any proof in bounded arithmetic. Z345,
Z353, Z361, Z369 and Z377 are interoperable finite pieces, not a
formalized E316 switching theorem or complexity-class separation.

Checked:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/BinomialRatio.lean`
Exit 0. Axioms reported for `switching_probability`:
`[propext, Quot.sound]`; no sorry or custom axioms.
