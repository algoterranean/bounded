# L1699 — Exact standard-degree criterion via polynomial length cuts, and a protected same-verifier obstruction

**Outcome.** We do not obtain a model with a standard degree for the entire relative verifier. We establish an exact criterion for that missing property in a particular model/parameter: stability of its certificate completeness under principal polynomial-length cuts of elementary extensions. We also construct, in the protected framework of ROOT1695, a genuinely complete fixed generic verifier with a nonstandard code/parameter for which no fixed standard polynomial certificate bound (even counting code size) is possible. This illustrates why cofiniteness/compactness alone does not turn a variable-degree verifier witness into a standard-degree witness. This is a same-verifier obstruction, not exclusion of all possible verifier witnesses in those models.

## 1. Exact data and principal-cut stability

Use ordinary binary-word arithmetic with marked raw formulas, the actual legal-CNF and Val(F,w) relations, LPV functions and a fixed polynomial-time open checker C(p,F,c). For ROOT1695 use the actual generic local evaluation trace relation, with p holding the code and parameter, and c the entire guessed/evaluation certificate, not a free asserted output. If additional distinguished A,B are to stay in the cut, incorporate them as paid components of p (or include their lengths in the base). Soundness/completeness in a given model M is

    (SC_p) ∀F [Legal(F) → ((∃c C(p,F,c)) ↔ ¬∃w Val(F,w))],

where C is defined without an artificial degree restriction. If original C includes a cap, that can be a fixed paid parameter too; the criterion applies to its accepted witnesses. Assume M models ordinary PV or U_FP (universal open theory) and SC_p. For all actual legal F, polynomially bounded width of marked SAT witnesses and the ordinary PV proof of this bound are required (our raw unary variable naming). This ensures absence/presence of positive witnesses absolute under the cuts below.

For an elementary extension N≽M (fix p), and a represented legal key F, write L=|p|+|F|+2. The principal polynomial-length cut

    I_N(p,F) = {x ∈ N : |x| ≤ L^j for some external standard integer j≥1}

contains p,F and every standard word; closed under all fixed LPV FP operations by their ordinary provable polynomial output-length bounds (standard numerical coefficients absorbed into some larger standard exponent since L≥2). With the induced structure this is a submodel of the universal theory inherited from N. The exact same interpreted code/parameter and checker C are retained; values and open checks on represented words agree. This is a **full number-initial cut of N**, not a term hull: all N-words of sufficiently small lengths occur. Legal F inside it is SAT in I iff SAT in N, since any genuine Val witness in N has ordinary polynomial width in |F| and therefore belongs to I. No similar unconditional bound on C certificates is available.

Define (SD_p) to mean there is one **external standard** integer k≥1, independent of F, such that M satisfies

    ∀F [Legal(F) ∧ UNSAT(F) →
       ∃c (C(p,F,c) ∧ |c| ≤ (|p|+|F|+2)^k)].

This is the fixed-standard-degree version measured relative to code/parameter plus input, weaker than input-only bounds. External k means a standard fixed LPV term per candidate k; not the internally quantified variable-degree comparison. The same condition for actual elapsed time follows when the certificate contains a full physical trace with elapsed time ≤its length; conversely explicit bounded physical histories of a fixed machine with polynomial overhead give a polynomial length cap. No claim about implicit compressed histories.

## 2. L1699.1 — Equivalence, in both directions

**Theorem.** For fixed M,p,C as above, the following are equivalent.

(i) SD_p holds.

(ii) In every elementary extension N≽M, every principal polynomial-length cut I_N(p,F) generated as above, with F an arbitrary represented legal key, satisfies SC_p on all its represented legal keys G (same fixed checker and parameter).

(iii) In some countably saturated elementary extension N≽M, for every represented legal F, if F is internally UNSAT then I_N(p,F) has a C(p,F,·) certificate.

Proof (i)→(ii): the first-order sentence asserting the bound with the particular standard k is preserved to N by elementarity. If G is in the indicated cut with base L, then |G|≤L^r for a standard r and |p|≤L. Any negative G has in N a C certificate of length ≤(|p|+|G|+2)^k ≤L^s for a standard s depending on r,k; hence that exact certificate is retained in I. Positive G has a genuine Val witness in I from the ordinary width bound, and N-soundness of C excludes any C witness there. Open-predicate absoluteness gives full SC_p for I. (ii)→(iii) by existence of a sufficiently saturated elementary extension.

Proof (iii)→(i) contrapositively: if no standard k works in M, then for every standard k there is legal internally UNSAT F with no accepted C certificate of length ≤(|p|+|F|+2)^k. Consider the countable type over p consisting of Legal(F), UNSAT(F), and all the conditions

    ∀c [|c| ≤ (|p|+|F|+2)^k → ¬C(p,F,c)]   (k=1,2,...).

It is finitely satisfiable in M by the hardest bound in any given finite list. Countable saturation realizes it in N. N still satisfies SC_p by elementarity, so this F DOES have an outer actual C certificate. Yet the principal cut I_N(p,F) retains none: every candidate c in I satisfies one of the excluded bounds. The key is legal and internally negative in I, retaining the same p, and all LPV open checks agree. Contradiction.

Consequently a proof-specific model construction for ROOT1695 at a **standard** degree can equivalently target the following precise preservation theorem: construct a model/parameter whose relative certificate closure stays complete when every word outside an arbitrary principal polynomial length cut is discarded, even after elementary enlargement. The original cofinal extension only produces a certificate somewhere in the old cofinal polynomial scale; does not ensure it lies in the scale generated by the individual F and p. Product padding of different external proof exponents does not establish (ii). This is a model-theoretic obstruction, not a complexity-theoretic assumption.

Input-only fixed degree is stronger; if a domain guarantees |p|≤(|F|+2)^b for fixed standard b then an SD_p bound there converts to an input-only polynomial by enlarging the exponent. Short inputs relative to a nonstandard p are not covered by that comparison. The protected model question asks for one same verifier of standard degree on all legal keys; a fresh verifier depending on each cut does not satisfy (ii).

## 3. L1699.2 — Explicit protected verifier that cannot be shortened to any standard degree

The mere existence of a complete variable-degree verifier does not imply its chosen witness can be kept and assigned any standard degree, even after charging code size. Here is an actual example compatible with the protected cofinal construction, not a fake execution or arbitrary standard-equivalent formula.

Work first over one finite T_Γ=PV₁+Γ (Γ finite standard-true universal open axioms) and finite protected ordinary checker list R as in ROOT1695. Under P≠NP, take the corresponding protected cofinal model M=K_Γ,R. Its fixed generic C_eval has one chosen p₀ (code/parameter) and internal degree word a with n=|a| nonstandard; every represented word has length ≤n^k for some external standard k. Preserve the protected anchor A, its actual exact bank B, and the universal omission of Val(A) and all listed R proofs. The ordinary represented NUMBER q=n#n bounds all represented word lengths and has |q|≤n (ROOT1695). The sentence ∀x |x|≤q is genuinely true in M and transfers to elementary extensions, although there need not be a represented word of length q.

Take a countably saturated elementary extension N≽M. The type {|W|>n^k : each standard k≥1} is finitely satisfiable: M contains fixed-term unary padding words of length n^{k+1} for each fixed k by closure and actual padding defining equations. Choose W realizing it. Necessarily |W|≤q in N; write b=|W| as a represented binary NUMBER. Its own bitlength |b|≤|q|≤n. Since p₀ was represented in M, |p₀|≤n^{k₀} for a fixed external k₀. Form the new paid parameter p'=Pack(f_pad,p₀,b), where f_pad is one fixed standard Cobham program described below, with polynomial-time explicit tuple serialization. Then |p'|≤n^K for some fixed standard K (on this infinite n), although the numeric b itself exceeds n^j for every standard j.

The actual fixed f_pad verifier on input F and certificate z checks:

* z has two explicitly represented fields c and v with actual local decoding;
* the original **fixed generic FP** checker C_eval(p₀,F,c) accepts (so c includes any original evaluation history);
* |v|=b.

There is no test of v's contents. The required witness includes genuine padding word v, not a binary claim of its length. This is a single fixed FP algorithm with p₀,b supplied as data; it does not need to execute a potentially nonstandard program from scratch, only verify the original explicit C_eval record. Implement it in the **same** generic operational verifier as ROOT1695 by using the fixed standard Cobham program f_pad and its canonical actual evaluation trace. The fixed-program correctness and local history projection there imply every accepted padded evaluation certificate contains the actual v of length b. Choose an ordinary framing with explicit padding field and length≥|v|, provable by ordinary PV; no compact encoding or proof compression substituted. The checker is not claimed standard-sound for every possible original p₀; in N it inherits soundness from this chosen p₀ by elementary extension. This is exactly the relative-vs-absolute distinction.

For every negative F in N the old certificate c exists. Pair it with the one represented W (reusable, unrelated to F), then build the actual evaluation certificate for f_pad by the fixed ordinary polynomial construction on the explicit words. For every positive F, no such certificate by original C_eval soundness and ordinary fixed-program projection. Thus SC_{p'} holds in N. **All** represented padded certificate and trace lengths in N still obey |z|≤q, by the old first-order bound preserved to N, hence the same internal degree a meets actual PowLE comparisons. Nothing requires a represented q-bit padding word: W was chosen inside the numeric bound. So p' is a genuine witness for the very same generic variable-code/degree equality.

For the one fixed standard raw UNSAT key F₀ (e.g. a single empty clause), every accepted padded certificate has length ≥b. For every external k,

    (|p'|+|F₀|+2)^k ≤ n^{Kk+O(1)} < b.

Hence SD_{p'} fails even measured relative to the code+input size. The principal cut generated by p',F₀ contains the binary **number** b, p',F₀ (and protected A,B if included in p'), but no word of length b; naturally no certificate survives. This remains true if all actual verification fuel/record sizes are included in the bound; the genuine guessed padding field itself already violates it.

N retains T_Γ, protected anchor and all finite omission sentences by elementarity. It cannot be the original cofinal polynomial-length model, since W exceeds every standard polynomial in n; we make no such claim. Importantly the old p₀ also still witnesses original variable-degree completeness, and our example does NOT show that p₀ or some other verifier cannot have a standard degree. It only refutes a generic demoting/shortening inference for an already supplied variable-degree code/parameter, using actual explicit certificate contents.

## 4. Simultaneous full U_FP extension by compactness

Use the SAME generic operational verifier C_eval across finite fragments, now with additional constants for the chosen padded p', degree and if desired p₀,b,n,W. Include the exact syntactic code-packing equation for p', ordinary length guard, SC_{p'}, generic variable-degree bound completeness, and for each standard k the first-order assertion that no accepted certificate for F₀ has length ≤(|p'|+|F₀|+2)^k. Also include U_FP, ExactBank(A,B), and the same universal omissions of Val(A) and all externally fixed standard-sound proof checkers.

For each finite subset choose finite Γ,R and model N above, interpreting the constants by its actual parameter and degree. It already realizes all k failures and all selected omissions. By first-order compactness, one model of full U_FP satisfies this enlarged theory under P≠NP. The selected generic variable-degree verifier fails every external standard-degree bound on that ONE fixed standard formula, even charging its (possibly nonstandard) represented code length. This is an explicit stronger same-witness obstruction in the fully protected joint setting, not a claim against existence of a different standard-degree complete verifier. Under NP≠coNP it remains consistent with the original independence result; the padded checker does not itself have uniform standard soundness for all arbitrary parameters. No effective enumeration of all sound standard checkers is assumed.

## 5. What remains

To establish the requested strengthened theorem, we must actually build a particular relative verifier p₀ with SC and stability property §2(ii), or otherwise prove a standard-degree bound measured by the individual raw F and paid code. ROOT1695's finite-cut extension produces certificates of arbitrary externally standard polynomial exponent in the cofinal base depending on the fixed proof and source data. This does not control certificates in each principal cut generated by p₀,F. A universal generic certificate checker being FP in its *certificate argument* also does not bound that argument. Our padded construction concretely demonstrates this logical gap; it is not evidence that the original unpadded relative checker necessarily fails the property. No further speculative complexity assumption introduced, no solution of literal D, no claim of novelty for classical compactness or principal-cut arguments.

Primary novelty context: ROOT1695 and A1690's visual audit of Krajíček–Pudlák CSL'89 pp.202–207, https://karlin.mff.cuni.cz/~krajicek/scan19.pdf, explicitly warns that the classical cofinal model need not have uniform standard polynomial proof bounds. The new point is the exact elementary-extension stability criterion for the chosen general relative verifier and the protected same-code padded construction. Krajíček, *Extensions of models of PV*, https://www.karlin.mff.cuni.cz/~krajicek/pv.pdf, uses external fixed polynomial degree with nonstandard machine descriptions, in contrast to the existing internal-degree theorem. All model arguments external mathematics; local Lean checks only validate logical/witness implications, not full model theory. No push.

Checks: four axiom-free small Lean lemmas for retention, type omission, padded existence and impossibility of a short padded certificate; 12,128 finite short-code/long-pad arithmetic controls and 512 explicit padding-frame controls passed. The finite numerical checks approximate each finite collection of growth inequalities, not an actual nonstandard universe or generic evaluator. No full Lean model-theory proof claimed.
