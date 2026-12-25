# Z369 — integer completion-factor and bad-incidence estimates (Lean)

**Status: independently Lean-checked, conditional on explicit combinatorial
enumeration hypotheses.** This verifies the numerical part of E316's
lower encoding-multiplicity argument and the incidence cancellation, not
the existence of the graph encodings or the full switching lemma.

For a restriction with ℓ>0 free paths per layer, p≤ℓ disjoint partial paths and u≤pk already fixed edges across k matchings, E316's extension construction asserts at least

    L = (ℓ−p)^(pk−u) ((ℓ−p)!)^k

compatible encoding graphs. The total number of compatible completions is F=(ℓ!)^k. Z369 proves, in natural numbers without division, reals, exponentials, or an assumed factorial inequality,

    2p²k ≤ ℓ  ⇒  F ≤ 2ℓ^u L.

This is a fraction at least 1/(2ℓ^u), slightly stronger than the previous E316 exp(−1)ℓ^(−rs) estimate when its 4p²k<ℓ premise and u≤rs hold. The improved constant is not needed asymptotically.

The proof first derives n!≤ n^p(n−p)! by induction. The telescope_power lemma derives the division-free Bernoulli estimate x^n·x≤ y^n·x+np·x^n for x=y+p; no analyticity or asymptotic assumption is involved. The hypothesis 2pn≤x then yields x^n≤2y^n by exact cancellation of the positive factor x. Combining this with n=pk and the factorial-tail bound proves completion_fraction.

**Variable bad witnesses are supported.** The main bad_fraction_variable lemma takes a finite list of actual encoding multiplicities e_b, one for each bad restriction b. Each may have different local p_b,u_b; assume the above extension-product lower bound separately and u_b≤t uniformly. Take B the list length, R the total number of restrictions, G the number of complete graphs, U an upper capacity of bad restrictions per graph, and C the number of compatible restrictions per graph. The other premises are the upper count Σ_b e_b≤GU and regularity GC=RF. Exact scaled finite summation and cancellation of the positive F then prove

    BC ≤ 2ℓ^t R U,
    hence if R,C>0, B/R ≤ 2ℓ^t U/C.

No shared p,u or division rounding is required. The E316 specialization uses t=rs, C=binom(N,ℓ), and the child/edge/list advice factor times binom(N−s,ℓ−s) for U. Their graph-theoretic derivation, binomial-ratio simplification, exact actual incidence relation, and bounded-arithmetic resource formalization remain open in Lean; Z361 and Z345 provide complementary finite counting and recovery pieces.

Verified command:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/CompletionMultiplicity.lean`.
Exit 0. All of `bad_fraction_variable`, `bad_fraction`,
`completion_fraction` have axioms `[propext, Quot.sound]`.
No sorry/custom axioms.
