# G2532 — exact proof-sensitive SAT guard and provable-reduction obstruction

## Summary and scope

This is a deliberately proof-sensitive comparison that distinguishes the actual conventional P=NP sentence D from standard-extensionally identical language formulations. It supplies an exact **negative representation-invariance result**: assuming standard P≠NP, there is a specific ordinary NP-complete language which is literally the same set of standard raw SAT strings, yet PA cannot prove that ordinary SAT polynomial-time many-one reduces to the guarded language. A model of PA can have conventional ¬D while the guarded language is internally finite and recognized by a one-pass DFA. This establishes why external correctness and standard polynomial equivalence alone cannot certify transfer of an independence theorem.

We also give an exact criterion for what a PA-provable reduction would mean, and a target-specific guard whose one-sided nonproof follows from consistency, but whose two-sided independence is precisely the original unresolved question. These are **not** proofs of conventional P≠NP independence from bare PA. No ETH/OWF assumptions, fake proof soundness or nonstandard arithmetic oracle is used.

Nineteen new Lean theorem declarations, nineteen clean axiom reports (two axiom-free, rest standard mathematical axioms only) verify the explicit finite-language DFA machinery, logical comparison and exact old raw SAT nonregularity prefix separation. The polynomial proof-checker and PA object-theory arithmetization arguments are external, not a fully kernel-checked PA metatheory.

## 1. Concrete length-guarded language

Let D be the conventional ordinary paid-clock deterministic SAT statement used in G2500: there exist valid ordinary TM code e and degree d≥1 which correctly decide actual raw SAT by (|F|+2)^d for every F, with the fixed malformed convention. Fix a recursively axiomatized arithmetic S whose **syntactic proof checker** can be implemented in time polynomial in actual proof-string length, with ordinary primitive-recursive serialization. S=PA or S=PA+¬D satisfies this: choose a standard finite proof calculus with explicit formulas, inference-line pointers and schema instance checks. PA induction axioms are recognized by syntax structure and literal variable substitution, and an added fixed sentence requires only equality. Checking a proof is a finite syntactic algorithm; not checking semantic truth of arbitrary PA lines. These usual proof-checker/compiler facts are used externally; no new native object-code verification is claimed.

Let Q(p)=1 iff numerical proof code p is a valid S-proof of 0=1, under the standard raw binary proof code. Fix an ordinary constant K at least the lengths of one legal known satisfiable raw formula and one legal known unsatisfiable raw formula. Define the guard on input length n:

    G_S(n) := [n≤K] OR [there is no p≤n such that Q(p)=1].

Define L_S(F):=SAT(F) AND G_S(|F|). This is an actual NP language with the original witness format and verifier, plus a deterministic guard: enumerate all numerical p≤n, whose bit length is O(log(n+2)), syntactically check each, reject immediately if a proof of contradiction is found beyond exempt lengths. The cost is n·poly(log(n+2)) plus ordinary fixed machine overhead, hence polynomial in the actual raw input length. This explicit **numerical code** cutoff matters: scanning all proof strings of length n would be exponential. Exempt prefix guarantees fixed YES/NO examples of L_S in every model without assuming Con(S).

Let D_S^g mean the conventional ordinary paid-clock P-membership statement for this explicit guarded language, and Reg_S^g mean existence of an ordinary finite deterministic automaton recognizing it on every raw input.

Inside PA the finite scan has the following two exact consequences:
- Con(S) implies G_S(n)=1 for every n, so L_S and SAT agree on all internal inputs.
- If Q(p)=1 for some internal p, put N=max(K,p); every n>N has G_S(n)=0, so L_S(F)=0 for all |F|>N.

The second consequence does not extract any true theorem from a contradiction proof. It only uses its actual syntactic code to trigger a finite length cutoff.

## 2. Actual finite cutoff compiler

PA proves every such *internally* length-bounded decidable language has a finite DFA, even for nonstandard N. Use primitive-recursive enumeration of all words of lengths≤N (finite list of Σ_{j≤N} 2^j possibilities) and actual PR decision computation of guarded SAT for each word via exhaustive assignments. PA proves all these computations total; this precomputation has no polynomial bound requirement because the *machine code* is existential in D, unbounded internally.

States are all binary words of length≤N plus one dead state. Start at empty word. On each bit append it while length<N; if N reached and another bit arrives enter dead, which loops forever. End-of-input accepts a live prefix precisely when that exact word belongs to the PR-constructed accepting table; dead rejects. The complete finite transition table and accept bits can be serialized by ordinary PR enumeration into a legal ordinary deterministic finite automaton, or directly into an ordinary single-tape TM which reads one bit per step and halts at end. Total time ≤n+2 on length n with fixed external degree 1. Its code may be nonstandard huge but PA proves existence, and we do not include construction time in runtime. Ordinary finite-table object-machine serialization and PA object-law proof are external arithmetic arguments.

Lean GuardedSAT2532.lean implements literal guard scan, wordsOf/wordsThrough exact membership, accepting table, concrete finite-state transition, run exactness for every input, and guarded_table_exact. This is precise finite-table semantics, not abstract “assume a finite solver”; actual ordinary compiler argument above relates it to the native clocked statement.

Consequently PA proves ¬Con(S)→Reg_S^g and even existence of guarded solver with standard fixed degree 1. D_S^g follows.

## 3. Exact P-membership disjunction and conditional independence artifacts

**PA proves**

    D_S^g ↔ (D ∨ ¬Con(S)).

D→D_S^g: combine ordinary SAT decider and actual polynomial guard scan with fixed polynomial overhead; degree enlarged by a PA-provably total elementary function of d and code size. Con(S)∧D_S^g→D by identical inputs/verdicts (guard always active). ¬Con(S)→D_S^g by §2. Classical case split gives equivalence. The Lean guard_disjunction checks the logical combination; actual arithmetic machine construction is external. This does not establish PA-internal equivalence to the old archived BinaryTDec automatically.

Take S=PA. In standard arithmetic Con(PA) holds (under the usual external consistency/standard-model assumptions). Hence L_PA is literally SAT on every standard raw word, no padding or recoding, so standard NP-complete. If also P≠NP, D_PA^g is false in ℕ, hence unprovable in sound PA. But PA+¬Con(PA) consistent by second incompleteness (assuming ordinary consistency/derivability conditions), and its model has D_PA^g by the finite cutoff. Thus the guarded statement is independent of PA under Con(PA) and P≠NP. **This is an intentional artificial guarded-language independence result; ordinary D not shown independent.** Its standard language equivalence depends on a consistency truth not provable in the theory.

The same result holds for any S as above with external Con(S) true and PA not proving Con(S), since PA+¬Con(S) then consistent by completeness. Conversely, if PA proves Con(S), D_S^g is PA-provably equivalent to D and the artificial finite-cutoff route is unavailable. In particular PA proves consistency of many appropriate weak fixed arithmetic fragments; replacing S with such fragments does not solve the original objective.

## 4. Exact many-one reduction criterion and a strong representation obstruction

Define Red_S: there exists one legal ordinary polynomial-time many-one reduction r from standard raw SAT predicate to the guarded L_S predicate, formalized with the actual ordinary clock and two-sided correctness for **all internal** raw inputs (including consistent malformed convention). Then

    PA ⊢ Red_S ↔ (Con(S) ∨ D).

Proof:
- Con(S) implies identity reduction.
- D implies a reduction: compute the actual SAT bit, output one of the fixed exempt YES/NO words. Those examples were chosen to remain respectively in/out of L_S even if guard fails at longer lengths.
- Red_S∧¬Con(S) implies D by composing with the internal finite DFA from §2. Classical split on Con(S) completes the equivalence.

A specific *identity* reduction certificate is even stronger: PA can prove its correctness iff it can prove Con(S). For if a contradiction proof p exists, choose legal satisfiable raw CNF with length >max(K,p), e.g. enough repeats of the positive x0 unit; the identity image is rejected by L_S. PA can construct that word and witness by PR repetition, giving direct counterexample to identity. Thus external semantic equivalence of raw languages is insufficient even for a simple syntactic identity proof.

Now choose **S=PA+¬D**, where ¬D is the exact ordinary P≠NP arithmetic sentence, fixed once. Under external standard P≠NP, S has standard model and is consistent. Hence L_S is exactly raw SAT on standard strings and is standard NP-complete.

If PA proved Red_S, it would prove Con(S)∨D by the above exact equivalence. S extends PA and has axiom ¬D, so S would prove Con(S). Gödel's second incompleteness theorem forbids this for the consistent ordinary r.e. theory S with standard proof predicate. Therefore

    **Under P≠NP, PA cannot prove Red_S.**

The result concerns existence of *any* actual ordinary polynomial reduction within the theory, not merely lack of a selected compiler proof. In standard mathematics the identity is a valid reduction. In S+¬Con(S), consistent by second incompleteness, ordinary ¬D holds by axiom while guarded D_S^g holds by finite cutoff, so there cannot be a reduction recognized by that model. Also D_S^g is false in ℕ under P≠NP. Thus it is independent of PA, and we have a positive guarded model where the ordinary negative statement is explicitly imposed. This is a sharp representation-invariance obstruction, not conventional independence.

In terms of the original priority, PA-provable Red_PA would suffice for bare PA nonrefutation under standard P≠NP (if PA also proved ¬D, its Red_PA↔Con(PA)∨D theorem would imply Con(PA), impossible). But this is not a credible independently established premise: identity correctness would already require Con(PA), and the exact equivalence shows what any nontrivial alternative must achieve. For S=PA+¬D the impossibility above is unconditional relative to P≠NP. No safe consensus assumption is manufactured from this observation.

## 5. Exact regularity comparison for literal old raw SAT

The original PaperII.lean unary-name token grammar supplies a simple genuine nonregularity argument verifiable in PA. Let pre_i=encoding of positive unit clause x_i (without final formula marker), post_j=encoding of negative unit ¬x_j plus terminal marker. Concatenation is the exact legal formula (x_i)∧(¬x_j). It is satisfiable iff i≠j, with dense witness assignment length max(i+1,j+1), bit i true, all others false. If i=j no assignment can satisfy both. The actual parser injectivity (RawParser.parse_complete) ensures no ambiguous formula encoding.

If a finite DFA accepts exactly raw SAT, each pair i≠j must have distinct states after pre_i and pre_j: same suffix post_i gives rejection for i and acceptance for j. With m finite states, use i=0,...,m to contradict finite pigeonhole; all code/witness constructions and finite arithmetic are PA-provable. RawNonregular2532.lean imports the genuine historical PaperII.lean, then checks exact pair encoding, semantic positive/negative outcomes, raw parser uniqueness and pairwise prefix-state separation. Final PA finite pigeonhole argument is elementary external mathematics, not fresh kernel arithmetization.

Thus PA proves ordinary raw SAT not regular and, using Con(S) equality and §2 finite DFA,

    Reg_S^g ↔ ¬Con(S).

For S=PA, assuming ordinary consistency and standard model, Reg_PA^g is independent of PA even **without P≠NP**. Standard language remains precisely raw SAT, nonregular; the independent regularity statement intentionally uses the proof-sensitive predicate, not ordinary SAT's provably false regularity. This exactly illustrates a known hazard in representation-dependent independence results instead of trying to advertise an unconditional conventional complexity result.

## 6. Target-specific proof guard separates one-sided and two-sided goals

Replace contradiction checker by the actual syntactic checker for PA proofs of the fixed sentence ¬D. Use exactly the same length guard and finite-table compiler. Write D_* for P-membership of this new explicit NP language. In PA the above arithmetic argument gives

    D_* ↔ (D ∨ Prov_PA(⌜¬D⌝)).

No proof soundness is invoked; existence of a syntactic proof code suffices for a cutoff.

Assuming consistency of PA, **PA does not prove ¬D_***, without even standard P≠NP. If it did, the equivalence would imply a PA proof of ¬D and of ¬Prov_PA(⌜¬D⌝). By the usual derivability condition, a proof of ¬D gives a PA proof of its provability, contradiction. Lean target_guard_no_refutation checks this syntactic derivability reasoning with external proof predicate and internal box constructor kept distinct.

But under external P≠NP:
- If PA proves ¬D, its actual proof has a concrete standard code, PA verifies that code and proves D_* (finite cutoff); no independence.
- If PA does not prove ¬D, no standard proof code triggers the guard. Standard D_* is false because the language equals SAT; no proof by soundness. Above no refutation gives independence.

Hence **under P≠NP, D_* independent of PA iff original D independent of PA** (standard model supplies PA nonproof D). The guard produces unconditional one-sided *artifact* nonproof; obtaining the other direction would require the original unresolved PA nonrefutability. This is a proof-sensitive exact criterion, not a solution via definitional games.

## 7. Prior art, significance and verification

Proof-sensitive/artificial computer-science independence is classical. Hartmanis & Hopcroft, *Independence Results in Computer Science* (1976), [Cornell report record](https://ecommons.cornell.edu/entities/publication/cab7f06c-9032-4a87-8f72-855a921de05a), describe independent complexity problems. Hartmanis, *Independence results about context-free languages and lower bounds*, IPL 20 (1985), 241–248, [DOI](https://doi.org/10.1016/0020-0190(85)90026-2), explicitly distinguishes representation-specific effects from stronger results invariant across recursive representations. Ben-David–Halevi (1992) and earlier indicator work already reviewed. The construction here belongs to that known proof-sensitive family; no broad novelty claim. Its material value to our project is the explicit exact PA reduction criterion, the S=PA+¬D choice giving impossibility of a PA-provable reduction under P≠NP, and actual raw grammar/finite-DFA semantics tying the warning to our own original code.

Fresh Lean 4.26.0: 13 GuardedSAT2532 + 6 RawNonregular2532 declarations/prints, two axiom-free, others standard propext/Classical.choice/Quot.sound only; historical PaperII recompiled for exact parser/semantic use. Finite controls use actual words/tables and raw unary formula pairs. Complete PA object-theory compiler and proof checker not fully kernel formalized. **Ordinary bare PA+D consistency remains unresolved; do not call this conventional P vs NP independence.** No commit/push.
