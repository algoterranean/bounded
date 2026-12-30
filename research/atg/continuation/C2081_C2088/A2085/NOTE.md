# A2085 — A finite-field projected witness-or-certificate lemma

## Exact parity identities and witness images

Pure mathematical Boolean assignment model over GF(2). The false indicator of a literal requiring bit b at variable u is u+b; for a clause C the falsification polynomial g_C is the product of its false indicators. For an explicitly checked complete parity truth-table CNF of arity k, each forbidden-row clause falsification is a point indicator. Their XOR sum is the parity-violation affine polynomial, **exactly as a polynomial**: both are multilinear and agree on the Boolean cube, so uniqueness of multilinear representation gives equality. Gaussian combinations retain exact clause-ideal multipliers.

Let affine envelope E of a carrier B be supplied by sound checked constraints, and let a public shared deterministic prefix give affine projection P and paid Boolean decoder D. Gaussian reduction computes image p(z), z in GF(2)^r, with independent basis and every genuine B witness covered. Enumerate 2^r labels; if one decoded assignment D(p(z)) satisfies first formula F, return that actual verified first witness. The candidate need not lift to a genuine satisfying carrier witness, since first Val directly checks it. No future record or auxiliary witness finding.

## Exact circuit-represented algebraic certificate if every label fails

For each label a with invalid decoded F, choose a violated F clause. Let δ_a=∏_i(z_i+a_i+1), so sum_a δ_a=1 exactly in GF(2)[z]. Moreover δ_a(z_i+a_i) equals the product of all other indicator factors times z_i²+z_i.

Introduced deterministic affine/XOR/AND/NOT decoder circuit gates u_k have defining equation e_k=u_k+f_k(inputs). For each label a and its particular known gate values c_i, construct a polynomial combination proving δ(u_k+c_k). XOR combines input deviations, NOT inherits deviation, AND uses exact identity
    u_i u_j+c_i c_j=(u_i+c_i)u_j+c_i(u_j+c_j).
Together with δe_k and the input Boolean identities this yields all deviations. For the chosen violated clause all false indicators f_j are 1 on that label. The exact product telescope
    ∏_j f_j+1=Σ_j (∏_{k<j}f_k)(f_j+1)
gives δ(g_C+1); adding δg_C gives δ. Sum over labels to obtain 1 as a polynomial combination of input Boolean equations, actual gate equations and decoded F clause falsifications. Coefficient circuits can share the recursion DAG and have size 2^r·poly(explicit prefix,decoder,clauses); do not claim their fully expanded polynomial size is polynomial. This gives a circuit-represented algebraic refutation with a checkable local derivation DAG using the displayed identity templates (not a generic deterministic polynomial identity test for arbitrary coefficient circuits) of the *decoded* image constraints when no first witness exists; the tiny Python controls expand polynomials exactly rather than treat test values as identity proofs.

For the special case where ALL residual literal forms of carrier B modulo E factor through the same projected coordinates, the chart is an exact decision classifier: each projected image point has a lift to the affine envelope, residual truth depends only on its image. If no label satisfies residual constraints, substitute z as actual affine row expressions in original y: z²+z is the sum of supported y_i²+y_i. Replace each projected clause falsification g' with the original g using the general product telescope and certified affine differences; substitute Gaussian-derived parity multipliers. This yields an actual ideal refutation of original Boolean CNF, circuit-represented, in that exact-factor case.

For a general first-return decoder with no first valid candidate, one may conclude the carrier B is UNSAT ONLY if an independently verified transport proof says every genuine B witness decodes to a valid F assignment. To compose an algebraic proof of B itself need appropriate actual polynomial derivations of those decoded clauses (or another sound transport proof for semantic UNSAT). Without transport, the certificate excludes valid-return contexts for this image, NOT ambient carrier SAT. It is invalid to treat arbitrary small output projection as a SAT decision procedure.

## Scope and controls

Pre-first shared-prefix projection and decoder must already be genuinely available within budget; labels 2^r and explicit evaluator/verification work paid. No theorem arbitrary ordinary PV proof source or expensive future full history admits that structure. No native code execution or full PV arithmetic proof in this alternate pure mathematical track.

Six Lean support checks, all axiom-free: AND deviation, Boolean indicator partition/annihilation, exact projected classifier iff, transported negative and no-return-only negative. Python expands GF2 polynomial identities exactly in small cases: eight parity-group ideal identities (arity1..4); complementary decoder refutation 3 multipliers/2 labels/8 checked identities; valid-image witness (0,1); mixed AND/XOR/NOT 7/4/28; 3-bit 9/8/88; zero-rank empty clause1/1/2; actual parity CNF refutation 10 original constraints/7 nonzero final multipliers after replacing XOR gate proof row by sum of original parity clauses; 32 affine Boolean substitution identities and product telescope. No networking or repository push.
