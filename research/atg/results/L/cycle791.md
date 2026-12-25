# L791 — Uniform standard-scheme totalization, and a certified escaping hole

Dependencies L755, L762, L771, L778, L785, E758/E765, D400/D408. We prove the pending compactness strengthening and a sharper dichotomy about coexistence with SAT-negative closure. Actual ordinary acceptance, native code, true tape origins, supplied terminal traces, and degree/comparator are retained throughout. There is no unconditional conventional TotalDec model established here.

## 1. Finite uniform coverage, with all certificate parameters unrestricted

Let M satisfy the exact old T with genuine ordinary positive decision acceptance Acc(A,D) and Miss(D), as consistently supplied by L755/L660. Use the same designated A,D throughout; in particular negative certificates below refer to this A, not the code eventually constructed. The exact ordinary marked raw syntax, original verifier V, and R630 comparator apply. Under Miss, every positive represented elapsed length is in the ordinary clock.

For any fixed standard finite list of genuinely formed FP predicates R_i(A,D,F,c), 1≤i≤k, suppose each is conditionally sound:

    T + Acc(A,D) + Miss(D) ⊨
        ∀F,c [Mark(F) ∧ R_i(A,D,F,c) → ¬SAT(F)].

For the intended list, these are the actual flattened finite diagram proof schemes of L778 §2; the condition follows by extending the finite assignments to h_+,h_s under the two original acceptance guards, not internal evaluation of proof syntax. Other arbitrary supplied parameters of the diagram are bundled into c; they are not restricted to named elements of M. More generally all following finite constructions work when this conditional soundness holds in the specific M, regardless of what theory proves it.

Let R be the fixed disjunction of these predicates (empty family: false). L771 §3 gives a genuine decision recognizer C for ∃c R(A,D,F,c), by L762's explicit supplied-stage dovetail with the ordinary decision A on the generated SAT queries. One positive query with certificate at width m and represented affirmative trace length τ suffices at supplied stage max(m,τ,1); prior rejected, negative, or divergent queries are never waited on without their supplied stage bound. A YES of C projects via acceptance soundness of A to an actual certificate. Thus C never accepts a positive F in M, and any negative F with some actual R certificate has a represented affirmative run of C.

Combine A and C in the genuine E758 finite-control bounded-stage race. At supplied unary stage s, run each actual source on its virtual copy of the physical F for s steps through the existing supplied-time interpreter, temporarily freeze after terminal, and check actual first affirmative status. A first affirmative of A leads to terminal YES of B; first affirmative of C to terminal NO of B. Deterministic tie resolution may be fixed, but both branches cannot ever have real affirmative traces on the same marked F under the displayed soundness. A genuine existing NO of A can be ignored by the race. Parameter code/data are literal, represented; each supplied stage has the same fixed polynomial simulation/rewind/buffer bound as L762/E758, with D400/D408 972 real scan rows, origins and actual trace. No oracle classification and no assumed stopping bound on either branch when negative.

For each positive F, A supplies an actual represented affirmative trace. At the corresponding supplied stage B has a represented YES (C cannot have accepted). Conversely any genuine B YES implies actual A YES hence SAT. For any marked F and actual c with R_i(A,D,F,c), negative soundness and supplied-stage completeness of C force an actual terminal NO of B. An earlier NO also meets the requirement. All these represented times are eligible at the same D by Miss. In particular M has a genuine code B such that

    Acc(B,D)
    Cov_i(A,D,B) :=
       ∀F,c [Mark(F) ∧ R_i(A,D,F,c) → ∃H AN(B,D,F,H)]

for all i in the finite list, where AN is the actual in-clock first NO checker. This statement covers **all F and all actual parameters/certificates** in M, not just finitely many named inputs. All functions in R are fixed externally; no uniform variable-syntax evaluation or induction over all nonstandard proof descriptions is used.

Additionally B can be chosen to have actual NO on any externally finite list of named old negatives: use L785 §1 finite literal preamble patching after the race, or include their literal equalities as one extra fixed verifier with these words as parameters. Preservation of every previous NO is important: a literal exact match rejects; on nonmatch the genuine simulated old race is untouched. Any matching input is genuinely negative. Thus every previous coverage statement persists at the same ordinary D. See L785 for exact marker and rewind constraints. Fixed polynomial trace existence for all literal preambles is with supplied literal lengths, not a bound relative just to n(F).

## 2. Compactness gives one genuine code covering every standard scheme over its entire new domain

Fix an arbitrary M of Acc(A,D)+Miss(D), and choose the L778 countable family (R_i) of all genuine fixed standard diagram-proof schemes for the original S_dec with A,D. This family is externally enumerable for the actual recursive theory, but no uniform verifier is needed. Extend the full elementary diagram of M by a single new code constant B and the assertions:

    Acc(B,D);
    Cov_i(A,D,B) for every standard i;
    ∃H AN(B,D,F,H) for every named old marked F negative in M.

All finite subsets are satisfiable in M itself: §1 covers the finitely occurring schemes globally and the finitely occurring named negative raw inputs. The elementary diagram is satisfied unchanged, since B is a new constant. Ordinary compactness yields an elementary extension N of M with one B satisfying the entire list. If desired first choose any genuine Skolem expansion of M to S_dec and use its full expanded elementary diagram; the race construction stays in the old reduct and does not modify old A,D,h_+,h_s.

Thus **one actual native B is ordinary correct-total over the entire old raw domain, and rejects every F certified by ANY standard original scheme, with arbitrary certificate parameters in N, including genuinely new F**. Global Acc(B,D) holds throughout N. Degree D has not moved.

Theorem L778 identifies the union of these existential certificate classes exactly with the inputs remaining negative in every original S_dec-extension (the equivalence is evaluated with the designated A,D and a given actual Skolem expansion of N). Indeed each certification condition is open and sound under original Acc; if no extension can add SAT, finite-diagram compactness supplies a standard scheme. Therefore if this N has SAT-negative closure relative to original S_dec, it is already TotalDec(B,D). More generally every unresolved negative input of B is upgradeable to SAT in some original S_dec-extension preserving the original A, D and old Skolem maps, since such an input cannot have an R_i certificate. The target is not merely to totalize longer and longer old domains: all the genuinely unavoidable negatives relative to the original universal theory have been uniformly covered.

However N is obtained by elementary extension, not by ensuring existential closure in S_dec. Taking an arbitrary e.c. extension afterward may violate the new global Acc(B,D) or the new coverage sentences; these are not axioms of original S_dec. Taking e.c. relative to an expanded theory requiring B's acceptance and coverage does not give the antecedent of L778 for original S_dec: finite diagram proofs in the expanded theory need not be amongst our original R_i. No claim of a model companion, automatically preserved saturation or closure, or implicit reflection is made.

## 3. Stronger explicit hole dichotomy, even with simultaneous global standard-scheme coverage

Suppose the starting M has *no* ordinary TotalDec witness in its old reduct; if it already has one, conventional consistency is established and this dichotomy branch is unnecessary. We will show that the compactness extension of §2 can additionally be chosen to have an explicit native trapped negative input which is nonetheless upgradeable in the original S_dec extension class. This is not an assertion that such M exists independently, and not evidence that no other model has TotalDec.

First, for every finite standard family of original schemes R_i and every externally finite set L of named marked negatives of M there is a genuine marked F_* in M satisfying

    ¬SAT(F_*) ∧ F_*∉L ∧ ∧_i ∀c ¬R_i(A,D,F_*,c).

Otherwise, the fixed finite disjunction of these R_i plus literal membership in L is a sound and complete existential FP verifier for negatives in that very M. Literal membership is sound because the named L elements genuinely have ¬SAT; no claim of soundness in arbitrary extensions without appropriate guards. L771 §3 then yields actual conventional TotalDec in M at the same D, contrary to hypothesis. (With M empty of negatives the completeness would be immediate and also contradict the assumption.)

Construct B_0 by §1 for the finite schemes and finite selected old negative list L. Now patch B_0 with a new literal exact-F_* probe: match enters stationary live self-loop, nonmatch rewinds and simulates B_0. Attach the genuine unreachable tagged row suffix encoding F_*, recovered by the fixed actual FP extractor Tail(B), as constructed and checked in L785 §3. The physical preamble uses the true origins; actual all-row live trap has 972 stationary self-transitions preserving scanned symbols. Its witness consists of actual supplied complete prefix through the literal match into the closed live state, and the singleton closed trap row certificate of E765. This is a represented polynomial-time witness in the explicit literal data, verified by the fixed genuine FP trap predicate Trap(B,F_*,K). We use exactly the existing native construction, not alternate traces or synthetic clocks.

Because F_* is negative, the literal trap cannot affect any positive F, and all B YESs still project to B_0 YES. Hence Acc(B,D) persists. Because F_* differs from L and carries no certificate of the selected R_i, the trap affects neither the named old NO assertions for L nor any of the globally quantified Cov_i in the finite list (all their antecedents at F_* are false); nonmatch cases simulate actual B_0, preserving every relevant represented terminal trace under Miss. The new B has Tail(B)=F_* and the actual trap K.

Now compactify simultaneously the entire type from §2 and the one additional assertion

    Mark(Tail(B)) ∧ ∃K Trap(B,Tail(B),K).

Every finite subset is satisfied by the preceding actual construction in M. Thus N can be chosen with **all** standard-scheme coverage and named old-domain partial totality, yet additionally carrying this explicit real certified trap on a raw term of the very B code. It has no represented terminal trace on Tail(B), by E765 local trap verification and L755 supplied-prefix determinism. Since Acc(B,D) holds globally, this raw F_* = Tail(B) is internally negative. Since every Cov_i holds, it has no R_i certificate whatever its parameters inside N. It is not an old raw element: for an old positive F Acc gives terminal YES, and for an old negative the named old-domain constraints give terminal NO, contrary to the trap.

Choose the original S_dec expansion of this N (or retain the expanded elementary diagram as above). L778's exact extension test gives an S_dec-extension P of N in which this same raw F_* becomes SAT. Its old genuine trap witness is preserved by the embedding; its closed actual original B computation still has no represented terminal. Consequently P **necessarily violates Acc(B,D)**, despite retaining original Acc(A,D)+Miss(D). This makes the obstacle to extending §2's compactness construction to original SAT-negative closure explicit: some genuine extension points destroy the newly acquired correct acceptance, rather than merely introducing a fresh negative without a certificate.

The result is a dichotomy for each starting accepted-with-Miss M:
- M already has conventional TotalDec; or
- M has an elementary extension with one actual B enjoying global original scheme coverage on every input, complete old-domain correctness, and a certified new negative hole which can become SAT in an extension preserving original S_dec but destroying B acceptance.

It rules out using those two kinds of coverage alone as a proof of totality, unless the original model already met the target. It does not rule out a different compactness type with no holes; in particular it does not state that all witnesses or all possible extensions have the defect.

## 4. Remaining genuine target

A successful model construction must find a uniform-covering extension from §2 in which every internally negative raw input is protected against SAT upgrades under original S_dec, or find an alternative native verifier that covers the remaining scheme-free holes. L778's localized criterion gives exact necessary-and-sufficient context. A nonstandard cutoff for uniformly checking standard proof descriptions (L771) remains conditional on genuine checker correctness and simultaneous original negative closure. No self-inclusive reflection, or e.c. of a changed theory without a proof of transfer to the original one, can be substituted. No additional ordinary clock or source model is used here. All new arguments are paper-level consequences of already audited fixed supplied-time constructions and ordinary compactness.
