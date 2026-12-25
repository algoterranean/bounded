# G639 — Red-team of the succinct-tower finite-reply cost and domination argument

Loop50 proposed stronger-theory theorem: an honest supplied-early-trace search-failure sentence with clock (n+2)^{d_m}, d_0=1 and d_(j+1)=2^{d_j}, actual unary-size m parameter, and polynomial-time saturated comparison (no enormous exponent witness). This report checks the time/size induction, assuming the independent E637/Z641 verification of the Buss/KPT extraction premise for a **single fixed proof** in a fixed T₂^i and its stated universal/conservative extension. It does not itself authenticate that metatheorem or claim independence of the original ordinary-exponent formula in stronger theories.

## 1. Fixed proof, no efficient PH oracle in the native machine

Suppose the fixed hypothetical proof yields a finite KPT disjunction with k ordinary fixed rounds and terms h_i, all polynomial time with an oracle in some fixed level of PH (an upper level covering all finitely many extracted terms suffices). A fixed PH language has a deterministic exponential-time upper bound 2^{L^{O(1)}} in the oracle query length L: use its fixed alternating polynomial-quantifier predicate, deterministically enumerate the full bounded tuple of witness strings, and evaluate the predicate. Each tuple length is bounded by a fixed polynomial, with a fixed number of quantifier blocks. An oracle-polynomial term makes at most polynomially many queries, each of length polynomial in its actual argument bit length. Replacing each oracle call by that deterministic algorithm therefore gives a fixed ordinary deterministic implementation with time at most 2^{L^c} (enlarge c and finite small-input constants), where L is the **sum of actual input bit lengths**. The same holds for actual output length. There is no native oracle instruction, no assumed efficient PH solver, and no use of a SAT oracle as a free step.

Critically extract the KPT disjunction from the entire universally m-parameterized sentence **before** instantiating m. The finite k, oracle languages/levels, polynomial exponents and deterministic programs are then constants depending only on the hypothetical proof. A different proof/extracted KPT term list for each numerical m would not give the needed bound. A fixed proof in the finite-level union can be placed at a single sufficiently large fixed level if the metatheorem applies there; arbitrary PA proofs are not covered by this argument.

## 2. Actual unary m and explicit self-code

Choose the literal word D of length exactly m (e.g. m binary ones, with any native auxiliary marker accounted separately). The native compiler C(s,s,D) is Cycle626's explicit polynomial-time finite-table generator with both literal program copies and D installed in the finite-state initialization. The algorithm code s is fixed once from the hypothetical proof, containing the deterministic brute-force implementations of the extracted terms and the fixed ordinary interpreter/simulator. The actual marked table e_m has length polynomial in m. The native machine regenerates exactly that marked code using its fixed compiler algorithm; no giant d_m text is installed or computed. In a flat KPT argument, the term receives the full chosen D word, not merely its numeric length m, and each previous reply receives the identical chosen representatives for universal parameters. Two-sorted numeric parameters, if used, have their usual actual unary complexity.

No state/time constants grow in hidden dependence on an instantiated proof of the m-case. Any fixed number of simulated work tapes is representable by the original two ternary work tapes with polynomial ordinary overhead; the compiler and native simulator are fixed. Term/trace fields may become enormous in m, but their actual bit sizes are explicitly counted throughout.

## 3. Canonical finite-reply recurrence

Set B_0(m)=(m+C)^C for a sufficiently large fixed ordinary C, initially bounding the actual table construction, literal parameters and fixed proof data. Inductively let B_(i-1) bound at least all data sizes and ordinary computation times required to reconstruct the earlier canonical Y_j,H_j and their actual native accepting times τ_j, j<i. This is a simultaneous size/time bound (not merely a bound on a numerical encoded clock).

The exact canonical Y_i is obtained by h_i(e_m,D,H_1,...,H_(i-1)); its full input bit length is at most a fixed polynomial in B_(i-1), because e_m is polynomial in m, all H_j are explicit charged replies, and k is fixed. Its deterministic oracle-free evaluation time and output length are at most exp(poly(B_(i-1))).

If Y_i is not Good, the dummy reply takes fixed or polynomial earlier-data cost and is already a false KPT matrix. If Good, the actual E_m run on its raw F_i recomputes the canonical earlier prefix and accepts by stage i (earlier duplicate raw formulas may yield another genuine verifying answer). This is the strictly earlier-stage argument of Cycle626: each prior actual E_m(F_j) simulation, used to generate H_j, terminates before the algorithm reaches candidate i; the new E_m(F_i) accepts on match before trying to generate its own counterreply. Recomputing earlier replies can simulate their entire actual native runs with the fixed polynomial universal-simulation overhead in τ_j, known actual code size, input lengths and stated trace data. Since τ_j≤B_(i-1), all these costs are polynomial in B_(i-1), even with another native interpreter overhead. There is no new same-stage recursive simulation before acceptance. The fresh expensive computation is h_i, at most exp(poly(B_(i-1))); comparing/storing/emitting its actual candidate and the ordinary-to-native simulation add polynomial overhead. Thus

    τ_i ≤ 2^(B_(i-1)^C)

after enlarging a single fixed C over the finitely many rounds. Once τ_i exists, an ordinary universal simulation records the complete actual accepting chronological trace through τ_i, including genuine output, static width/rank fields, exact raw formula and actual checking assignment fields required by the supplied-data convention. Its record length and computation cost are polynomial in actual e_m length, n_i, τ_i and D length. Any replied unary number represented by a word of length ≤τ_i has actual charged size ≤τ_i; if the proposed early-trace syntax uses binary time, it is even smaller. The succinct comparator/cap data involve m and saturated values, no value d_m written in full. Their computation and length are polynomial in their actual supplied data (see §4). Thus construction of H_i also costs at most exp(poly(B_(i-1))).

Choose C large enough to absorb all of these factors (including adding total earlier reconstruction cost), uniformly over fixed i≤k, and if necessary increase B_0 for finite small m. We may take the explicit simultaneous bound

    B_i(m) = 2^(B_(i-1)(m)^C),       i=1,...,k.

This bounds actual canonical acceptance and reply construction for every m sufficiently large; no assertion about the machine's runtime on arbitrary unbounded off-family input is necessary. The counterreply may not refute the desired matrix at some small m, but remains a defined actual early accepting trace and its exact clock comparison value. Candidate computations never require a *correct refuting* reply before the final m choice. Thus no circular dependency on astronomical exponent dominance.

## 4. No hidden tower materialization, explicit domination

For elapsed τ≥1, saturated exponent recursion may compute q_0=min(τ,1), q_(j+1)=min(τ,2^q_j), j<m. To implement one step, compare q_j to ceil(log₂ τ); if at or beyond that threshold return τ, otherwise the exact number 2^q_j has bit length O(log τ) and can be formed by a shift. Thus the entire recursion uses m elementary bounded steps with bit lengths ≤O(log τ) (including guard conventions), not d_m bits. It yields q_m=min(τ,d_m) by induction: if a previous level is saturated, 2^τ≥τ remains saturated; otherwise it computes the exact next cap. To compare τ with (n+2)^d_m, compute min(τ,(n+2)^q_m) by repeated squaring with every multiplication capped at τ (and cap the base). If d_m<τ, this is exact capped ordinary power. If d_m≥τ, base≥2 and 2^τ≥τ, so the comparison is true exactly as required. Guard τ=0 separately if allowed. The whole check is polynomial in actual m, bit length of τ and n, and in the supplied trace data if that is part of the checker. No enormous exponent value or ordinary full polynomial-clock tableau is supplied. R638 handles the precise chosen predicate/certificate convention; this observation only audits the cost dependency.

For the recurrence above define T_0(x)=x, T_(r+1)(x)=2^{T_r(x)}. Since B_0 is polynomial, B_0≤T_1(m+C) for all sufficiently large m. For any B≥B_0 large enough, B^C≤2^B, so

    2^(B^C) ≤ 2^(2^B) = T_2(B).

Inductively B_i≤T_(2i+1)(m+C). Let h=2k+1, a fixed integer depending on the hypothetical proof but not on m. For m≥h,

    d_m=T_m(1)=T_h(T_(m−h)(1)).

Induction gives T_r(1)≥2^r for all integer r≥0; hence eventually T_(m−h)(1)>m+C. Strict monotonicity of T_h gives

    d_m > T_h(m+C) ≥ B_k(m) ≥ τ_i

for every Good canonical candidate simultaneously. In particular

    (n_i+2)^{d_m} ≥ 2^{d_m} > τ_i.

The actual early accepting reply for each Good candidate therefore refutes the guarded lower-bound matrix at this one m; non-Good dummy cases already false. This is the same final contradiction to a fixed KPT disjunction as Cycle626, now with actual deterministic elementary rather than polynomial cost.

## 5. Scope and review conclusion

No substantive cost-loop or tower-domination gap was found **conditional on the independently checked fixed-proof KPT extraction and exact honest early-trace formula**. The argument does not need efficient PH oracle access, does not treat d_m as an input-size parameter, does not choose proof rounds after m, and does not request an unbounded power certificate. Its decisive advantage over fixed quadratic L₂ and ordinary unary d for PH terms is that a *single fixed* elementary-height recurrence is dominated by the honest unbounded-height exponent sequence while m stays small and actually represented.

For every fixed standard m the native clock is an ordinary polynomial of fixed finite degree d_m; the sequence is cofinal in ordinary exponents. Thus the proposed standard-equivalence proof to full P≠NP is compatible with this cost argument (not an assertion of uniform elementary evaluation of the full clock). Conditional independence in the fixed T₂^i/S₂^i scope would additionally require the correct witnessing premise and exact standard truth/soundness. Neither the original fixed L₂, the old ordinary-exponent formula at stronger theories, arbitrary equivalent formulations, nor PA/ZFC follows from this review. No novelty claim.
