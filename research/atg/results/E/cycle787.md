# E787 — Direct conventional WTS extractor must generate a hard satisfying-witness function

Dependencies E765 §7, E769, E766/E780, D688, R630 and PI218. The goal is the exact ordinary WTS/TotalDec lower statement. This theorem strengthens raw-variable/width feedback constraints to a genuine **succinct witness** constraint on the same actual late positivity-upgrade key. It uses finite ordinary witness-circuit enumeration with complete true verification; no general compression or NP search oracle.

## 1. Concrete standard native witness-index enumeration

For a valid marked raw formula F of length n, let t be its greatest appearing unary variable name, so dense checking assignment length is exactly t (including absent intermediate names). Compute t by the actual native parser. For t>0 let k=ceil(log₂(max(1,t))); for t=1 the input index may have zero bits. A Boolean circuit with k designated input bits and one output describes a *dense assignment* by its evaluation on binary indices j=0,...,t−1 in the fixed canonical order. Use the ordinary acyclic fan-in-two AND/OR/NOT basis, constants and inputs, with gates in topological order and a designated output pointer (input/constant output permitted). Count only actual ordinary gates and explicitly include input count and topology in the description; no unbounded-fan-in shorthand. For t=0 test the empty dense assignment.

Given standard ordinary positive gate bound s, enumerate all such circuits on k inputs with ≤s gates. An explicit integer-loop enumeration over all gate types and predecessor pointer fields and the output pointer has at most

    2^{C(s+1)log₂(k+s+2)}

descriptions for fixed C (invalid codes can just be skipped), using binary pointers of logarithmic width. For each actual circuit expand all t dense output bits by literal evaluation on indices, then check original genuine V(F,w); return any verified witness. Total standard runtime is bounded by that count times fixed polynomial in n+t+k+s+2, including real output construction. No arbitrary evaluation on unavailable inputs, no theorem about verifying nonstandard succinct circuits in a weak theory needed. If no verifying assignment-index circuit of this size exists the procedure simply reports "none found", not UNSAT. There is no assumption every satisfying formula has small indexed witnesses.

This is the same genuine source-level kind of witness expansion used in the prior *tally* easy-witness conditional route D688, but here applied to the actual proof-selected late repeated-key witness of conventional WTS on a much larger, representation-dependent threshold. It is a necessary obstruction on the actual canonical dialogue, not a global class premise.

## 2. Embed a charged circuit search in the actual binary WTS dialogue

Suppose actual bare PV₁ (or exact binary-string VPV translation) proves negative conventional TotalDec. By E765 it proves the exact WTS negative. Obtain the finite q-pair actual KPT list (F_i,a_i) in E,D and earlier genuine H as E765. Use the actual E780 earliest raw-key self-code and bounded mixed true solvers, but add the concrete §1 witness-index procedure to the earliest matched raw key. It tests actual current and otherwise genuinely supported checking assignments first, then bounded ordinary searches. On any successful witness it physically emits the checked dense assignment and genuinely halts; on true raw-negative result from a full correct SAT solver, reject; otherwise on exhaustion genuine provisional NO, exactly WTS's previously analyzed same-key upgrade. A later repeated key uses the complete genuine first source history; never alter it and never read supplied checking component as physical input.

For actual binary d=2^L, choose positive ordinary rational δ,ε with δ+2qε<1. As E780 set

    r_i=2^{floor((δ+2iε)L)},   B_i=2^{r_i},
    s_i=2^{floor((δ+(2i−1)ε)L)}       (i=1,...,q).

Use the actual native circuit enumeration with gate bound s_i, cut off at virtual time B_i in the source just like other genuine solvers. Construct all bounded counters with explicit charges. There are only fixed q query positions; true earlier native chronologies, active data sizes and ordinary runtime are charged as in E780. In particular, if S_i encompasses real previous history sizes, source representation and current actual raw/witness pair sizes,

    log₂(S_i+2)=O(r_{i−1}+L).

The native unary-name grammar ensures t≤n≤S_i. Hence k≤O(r_{i−1}+L) and log₂(k+s_i+2)=O(L). The logarithm of actual full indexed-circuit enumeration time is therefore

    O((s_i+1)L + log₂(S_i+2)) = o(r_i),

since s_i/r_i ≤ O(d^(−ε)) and r_{i−1}/r_i≤O(d^(−2ε)). Fixed polynomial interpreter overhead, enumeration data storage, literal output verification, earlier replay, and complete real trace serialization are absorbed by the same bounds. Thus if F_i is genuinely positive with some verifying assignment represented by such an indexed circuit, the deterministic source procedure finds one before cutoff and cannot have replied NO. This remains true no matter how many variables the raw input contains, provided its actual length respects the charged prior-data bounds already used in E780. The optional synthesis solvers/true raw solvers run within their preassigned stage budgets, no fake histories. Global finite induction log actual H_i=O(r_i), r_q=o(d), makes every actual terminal reply within original ordinary clock.

## 3. Consequence on the true late same-key verification event

All genuine terminal responses meet O,Trace,Halt. As in E765, a true disjunct must have a later ordinary verifying checking assignment a_j at a raw key F_i whose actual earlier source reply was rejecting. In the combined E780+§2 source this F_i necessarily satisfies ALL of the following:

- it has more than d^δ distinct variable names and actual incidence treewidth greater than d^ε (genuine raw enumeration and incidence solver did not solve it in time);
- **every genuine dense satisfying assignment of F_i requires more than s_i gates in the actual Boolean index-to-bit circuit convention** (otherwise its real expanded witness would have been found before commitment);
- the designated later actual verifying a_j either exceeds the explicit bounded evaluator computation cutoff T_i or its actual composed witness-synthesis CNF G_ij has incidence treewidth >d^ε (if that variant is included with identical source construction). These are same-key conditions in this one combined actual physical code. Do not merge observations from independent code variants.

This is an actual proof-dependent witness lower bound threshold s_i≥2^{(δ+ε)L−1} on the eventual genuine conventional query, not a lower bound on computing SAT with that clock. In particular the witness may be described by a fixed FP program on future full records, yet that need not give a small Boolean circuit for querying its bits only. In a proof's true hypothetical bad transcript, the late witness has to escape even deterministic enumeration of such short compressed descriptions. An arbitrary formula of huge dense length can still have extremely easy witnesses, and arbitrary high graph width does not imply any of these compressed-witness lower bounds. The result separates those resources.

A direct sufficient premise for no such proof is any genuine theorem saying that, for each putative extraction, this exact proof-specific generator always yields a verifying indexed circuit of size≤s_i on all its eventually positive keys (or low raw/composed width or timely genuine witness instead). This need only hold at arbitrarily large L along the actual source paths. It is **not** asserted that ordinary P≠NP implies such easy witnesses or a fixed universal bound for all exponentially lengthy CNFs. The earlier D688 tally easy-witness assumption is different and remains an extra assumption; its relation to these feedback-dependent high-size raw keys is not assumed.

Optional actual proof-system certificates: at the same stage search all bitstrings of length≤s_i for an explicit standard-sound fixed ordinary FP UNSAT proof checker R. If one passes, actual standard soundness makes a negative label safe (only standard actual inputs used here); this costs 2^{O(s_i)}poly(S_i) and fits the same cutoff. Such a certificate cannot occur on the eventual positive upgrade, by soundness. It may resolve other chosen negative keys and reduce unsafe scheduling but yields no automatically complete negative verifier or generalized arithmetic soundness theorem. No use of nonstandard proof reflection.

No engineered clock, fake chronology, or arbitrary SAT oracle. This strengthens the conventional proof-specific residual condition only; unrestricted WTS/TotalDec negative nonproof under standard P≠NP remains open.

### Finite actual verifier controls

[index787.py](../../experiments/ground_stage/index787.py) enumerates genuine topologically ordered Boolean index circuits over constants, input bits, AND/OR/NOT for dense length 1..8 and budgets 0..2. Literal circuit outputs evaluated at all indices. 240 random native raw formulas and 240 native unique-witness unit formulas tested with original parser/V; 194 small-circuit affirmative answers versus 208 actual satisfiable random formulas, 266 distinct bounded indexed assignments enumerated, and explicit 3-input parity assignment absent from one-gate family while constant assignment available at zero gates. Empty conjunction/assignment verified. Controls establish actual finite enumeration and dense verifier behavior, not a general witness lower bound or full native serialization.
