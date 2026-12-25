# L858 — Guard localization and short-index isolation for effective unary witness coverage

Dependencies L850, L843, Z834, L660/R630, E765. Target genuine TotalDec in a canonical FP hull, not L828's negative totality model. New results: the first-r genuine-history guard in L850 forces every represented successful certificate to be supported by a bounded standard entry index, giving exact negative-open localization and ruling out a growing-guard workaround. Separate natural complexity sufficient condition for unary search coverage: E=NE plus short-seed minimum isolation (or NP=coNP) yields the actual unary witness routines by short-index bit queries. No derivation from P≠NP alone.

## 1. Exact localization of the guarded negative checker

Use L850's actual enumeration of clocked FP unary witness routines h_j and actual safe-pair list, and its R checker. A certificate selecting entry r supplies a genuine trace of the list enumerator, correct raw generator and P-set membership computations, PLUS genuine complete clocked output computations of every h_j on 1^m for j≤r. All first-r actual outputs must fail the original verifier on the very same F. Local trace verification is FP in supplied record size, actual histories explicit, not compressed metadata. The enumeration can include ordinary deliberately slow dummy routines; indeed a full enumeration of actual clocked programs already includes programs that output the same trivial word after a mandated polynomial number of real steps.

**Guard localization lemma.** For any fixed FP unary certificate routine c(1^m), on every sufficiently large m at which its supplied certificate is accepted, the selected r is bounded by one fixed standard integer depending on the routine. This holds independently of whether the listed pairs are safe.

Proof: choose one standard integer C and constant K bounding the actual complete certificate length by K(m+2)^C. Pick a standard index J of a genuine clocked unary witness routine which takes at least (m+2)^{C+1} actual elementary steps before returning a fixed word (literal nested counters realizing this fixed polynomial delay, no dependence on formula). It appears at a finite standard index; use a genuine interpreter run whose complete supplied trace has at least that many rows (ordinary actual interpreter overhead cannot erase these actual source steps). For every sufficiently large m, if r≥J the R certificate must include this very complete trace by the actual first-r guard. Its size alone exceeds K(m+2)^C, impossible. Thus accepted r<J eventually. No assumption of minimality of c, actual outer runtime, or complexity of SAT is used. This is why the explicit complete-history convention matters: a succinct asserted output proof would be a different checker, not this lemma.

Corollary for the Stone space of P-decidable unary sets modulo finite. For every FP representative g_i, write N_i(R) for the union of clopen events of actual accepted R certificates on that key, as in L850 §3. If the effective list consists of safe pairs (allow finite empty sets), a fixed negative-cert representative succeeding on a U-large set must have one fixed entry ordinal r<J on a U-large subset by the ultrafilter finite partition property. On that subset the actual raw equality is F=g_{i_r}(1^m), m∈S_r, and all first-r witnesses fail. Conversely for any fixed r, on the P set

    T_{i,r} = {m : g_i(m)=g_{i_r}(m), m∈S_r,
                         ¬V(g_i(m),h_j(m)) for all j≤r}

all supplied actual computations of these finitely many fixed programs have polynomial total size and an actual FP certificate routine writes them. Therefore the exact negative open is

    N_i(R) = ⋃_r [T_{i,r}].

Because entry r is safe for g_{i_r}, the finitely many guard failures on S_r can be omitted modulo finite. Thus equally

    N_i(R) = ⋃_r [ S_r ∩ {m:g_i(m)=g_{i_r}(m)} ].

This strengthens the forward covering inclusions in L850 to an exact description for its particular guarded checker; the raw generator equality matters because two generator codes may name the same represented F. There is no extra certifiability obtained by selecting an unbounded/nonstandard index, even for a maliciously changing represented certificate routine.

This theorem applies also along the relative Stone space modulo any fixed infinite S (finite exceptional sets restricted to S). It is consistent with L850's direct conflict argument, which did not need localization. It gives a precise reason why one cannot repair an arbitrary unsafe effective list by requiring the guard index merely to grow without bound on the selected lengths: any such accepted negative certificate in the FP hull would require complete real histories exceeding every fixed polynomial in its unary index. This is a genuine trace-size obstruction, not a failure to encode a large number in a short word. If the candidate list contains only safe entries, fixed standard r is exactly what is needed to obtain an actual FP certificate on its neighborhood.

## 2. A computational route from short-index isolation

Recall the Z834 global unary-generated-search condition UGS on S=ℕ: for every fixed ordinary FP unary CNF generator g(1^m), there is a fixed FP unary routine returning a genuine verifying dense assignment whenever the generated CNF is satisfiable, apart from finitely many m. Its actual literal learned code family gives genuine TotalDec in the canonical FP hull, and P≠NP yields conventional independence. This is a functional search property, not merely deciding tally SAT. We identify a concrete sufficient standard complexity condition that avoids assuming arbitrary exponential-length search directly.

Use usual E=DTIME(2^{O(n)}), NE=NTIME(2^{O(n)}). Suppose E=NE. Fix a unary generator g. Let L(m) be the actual dense assignment width of its genuine native marked CNF (including unused variable names as per original V), bounded by a fixed polynomial in m. Use binary representation of m as the short input, with log(m+2) bits.

**Short-seed minimum-isolation premise for g.** There is a fixed standard FP procedure taking (1^m,s) with |s|≤C log₂(m+2), returning an array of integer weights w_{m,s}(j) on the actual L(m) bit positions, each nonnegative and at most m^C+C for a fixed constant (increase C as needed). For each sufficiently large m with SAT(g(m)), at least one such seed makes the genuine satisfying dense assignment of minimum weighted sum unique. Enumeration of all such seeds has polynomial size in m. The procedure may depend on g; no uniform global SAT-isolating compiler is assumed. The same argument works if the seed parameter instead selects an actual polynomial-time checkable refinement predicate that leaves a nonempty unique satisfying assignment, with all data generated from short (m,s), or with polynomially bounded integer weights on such a refinement. Malformed negative raw formula cases reject. This premise is a deterministic short-seed isolation property, not the standard randomized Valiant–Vazirani lemma with an unrestricted long seed; the latter does not supply the required short-index enumeration.

Under these hypotheses every such generator g has an actual FP witness routine:

For each seed s, compute the actual weights in poly(m) time. On short input (binary m,s,b), the predicate

    ∃a [ V(g(1^m),a) AND sum_j w_{m,s}(j)a_j ≤ b ]

is in NE, since the full generated formula/weights/witness/verification use a fixed polynomial in m operations and all short input lengths are O(log(m+2)) (use b≤L(m)(m^C+C), a fixed polynomial). Under E=NE a fixed deterministic E routine decides this short-input language in poly(m) time. Query existence and binary-search the least b with a satisfying assignment. Then for each j≤L(m), query the short-input NE predicate

    ∃a [ V(g(1^m),a) AND weight(a)=b AND a_j=1 ].

Use E=NE to decide each bit predicate in poly(m), with binary bit index length O(log(m+2)). Concatenate the returned bits, verify using the actual original V, and output genuine witness if verified. For any seed whose min-weight satisfying assignment is unique, the bit answers are exactly that assignment. Other seeds may produce a nonverifying mixture; this is why the full original verifier is applied and another seed tried. No correctness assumption for such mixtures. Seed count, threshold bit length, output bit width and per-decision time are polynomial in m with fixed exponent depending only on this g and its isolation family. All required loops are standard polynomial-time operations on the actual unary input, and any finitely many exception m can be hardwired as in Z834. No adaptive prefix of exponentially long binary input is submitted to an E algorithm; every query has the stated short length.

If the premise holds separately for every fixed FP unary generator and E=NE, global UGS follows. If instead there is a common infinite c.e. S and the isolation guarantee holds for every fixed g eventually along that S, the local UGS condition of Z834 follows with the same actual routines (outside S they may fail). Consequently genuine ordinary TotalDec exists in the canonical FP hull by the already audited Z834 construction, and under P≠NP the conventional lower is independent at the canonical endpoints and their covered weak reducts. No higher PH closure automatic. We do not infer this isolation premise from randomized isolation or from P≠NP.

## 3. Simpler sufficient decision-collapse conjunction: E=NE plus NP=coNP

Under NP=coNP, for each positive native CNF F, the relation

    Lex(F,a) := V(F,a) AND there is no lexicographically smaller
                            genuine dense verifying assignment of F

is in NP (the negated smaller-witness predicate is coNP, conjunction with polynomial V remains NP). It has exactly one a for each genuinely positive F with the prescribed dense width. Fix a standard NP verifier for this relation; its certificates can be arbitrary polynomial length in |F|+|a| and need not themselves be unique. For a fixed unary generator g, the short-input languages (binary m, binary j)

    ∃a Lex(g(1^m),a),
    ∃a [Lex(g(1^m),a) AND a_j=1]

are in NE: generate the actual formula in poly(m), guess the actual polynomial-length assignment and Lex verification certificate, run the actual fixed NP verifier. E=NE yields ordinary deterministic E decision on the short input. Reconstruct the unique dense a by querying the bit language for each j≤L(m), with total time polynomial in m; return only if the actual original V verifies. This gives global UGS for every fixed generator, hence conditional genuine TotalDec by Z834. This is a different sufficient conjunction of standard complexity assertions; their compatibility with P≠NP is not established here. E=NE alone is NOT claimed to give functional exponential search, since generic prefix self-reduction requires long prefix inputs, outside the short-index time accounting. NP=coNP (or a suitable NP-checkable unique-assignment refinement) is the additional resource that avoids this obstacle.

## 4. Limits for effective Stone co-cover

Section 1 rules out a tempting way to use L850's unconditional stable negatives: enumerate all possible neighborhoods, including unsafe ones, but force the tested guard index to diverge so every fixed positive witness routine is eventually checked. The represented negative certificate side would then be empty. A genuine effective safe co-cover, a checker with local compatibility not requiring diverging complete histories, or one of the above actual unary-search premises is still needed. Sections 2–3 give conditional complexity routes to LCC/TotalDec, not effective enumeration of all safe neighborhoods from P≠NP, and no implication that the clock-free positive nonproof model of L838 furnishes the opposite conventional polarity. The unrestricted actual conventional nonproof remains open.
