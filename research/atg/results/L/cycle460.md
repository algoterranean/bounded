# L460 — simultaneous-clock type and one-generator countermodel criterion

Cycle 460. Dependencies Z32, L65, L436, PI199, L452 and E461. The unchanged marked native v1 verifier and original fixed quadratic clock remain in force. This is a concrete model-theoretic dual to the certified clock families, not a proof that the requisite type is consistent. It avoids semantic NoRef₂, artificial consistency traps and the invalid inference from an arbitrary polynomial *length* cut to a PV term substructure.

## 1. Same-input clock-failure type

Work in the full ordinary universal PV₁ language, including the fixed polynomial-time verifier W(e,w) = W_run(e,w) of Z32 and the actual fixed-code bounded interpreter/compiler of L65/L436. Invalid tables have their usual verified genuine default, so any counterexample to L₂ is legal. Let T be any first-order theory extending this bare PV₁ (not necessarily universal); it can have more language, but all tests below are in the PV language.

For each fixed ordinary a≥1 let F_a(e) be the actual open PV all-failure predicate of E461 with **m=|e|**, the shared field encoding e, d=floor(log₂(m+2)) and B=(m+2)^a. It says that all binary meta-programs of length≤d fail to return a genuinely verified W(e,w) record within that supplied meta-clock. In this definition the input e is required to be valid separately, the code enumeration and bounded evaluation are actual PV functions, and the original native quadratic W clock is not replaced. The evaluator freezes on a finished result; hence, for every fixed pair a≤b, PV₁ proves

    F_b(e) -> F_a(e).

The fixed-code simulation proof is the one in L436/E461; no truth of arbitrary variable code is asserted. All these are ordinary fixed-polynomial arrays, with no variable-length exponent totality.

Define the following type in a new constant z:

    Valid(z);
    |z| ≥ j                 (one clause per standard j);
    F_a(z)                  (one clause per standard a≥1).    (*)

The same z must satisfy **every** fixed polynomial clock failure; it is not a list of independently chosen counterexamples. The type has a simple effective enumeration. Neither membership in the type nor simultaneous satisfaction is asserted to be decidable in a model.

Define eventual exact-length coverage C_(a,j) as

    ∀e (Valid(e) ∧ |e|≥j -> ¬F_a(e)).

Then (*) is finitely satisfiable over T iff T proves no C_(a,j) for any fixed standard a,j. Indeed for the forward direction each C_(a,j) contradicts two clauses of the type. For the reverse direction consider any finite subset of the type. Take the maximum a of requested exponents (at least 1) and maximum j of requested length thresholds (at least 1). The theory T plus ∃e[Valid(e)∧|e|≥j∧F_a(e)] is consistent by the assumption and first-order deduction. Its witness satisfies the finite subset by the checked implication F_a→F_b for each requested b≤a. First-order compactness now supplies a single ambient M⊨T and e* satisfying the entire type. In particular e* has nonstandard length, regardless of the ordinary standard behavior of any true FP selector.

This exact-length tail formulation is distinct syntactically from E461's padded budget m≥|e| covering every shorter e. The two are equivalent **as metatheoretic existence of some fixed a,j with a proof of coverage** when T extends PV₁ and original L₂ is standard true. For one direction use any fixed padded-list proof at m=|e|≥j. For the other use the exact-length evaluator for |e|≥j; finitely many legal codes of length<j have genuine standard finite W witnesses by standard truth of L₂, whose complete concrete verifier computations give bare PV proofs of the open facts. PV proves that |e|<j implies e is in that finite ordinary list (a finite case analysis, however large). A fixed PV selector uses the hardwired genuine short records in that branch and the first-passing exact-length candidate otherwise. Thus T proves correctness of this term. Compile that same fixed term into the actual padded E461 clock family, proving a possibly larger fixed exponent and threshold suffice. The argument uses the supplied standard finite witnesses, not a uniform standard truth reflection theorem. Under P≠NP the needed standard truth is available. If L₂ is false, the one-generator construction below still works whenever (*) is consistent, but the finitely many short exceptions cannot simply be filled.

## 2. One generator suffices in the universal PV reduct

Let H be the substructure of the PV-language reduct of M with domain all values t^M(e*) of ordinary fixed one-variable PV terms t. All constants are included, and H is closed under every PV function by literal term composition. Relations are restricted as in an ordinary first-order substructure. Since PV₁ has a universal axiomatization in its full PV language, H⊨PV₁. In particular fixed open formula truth with parameters in H is absolute between H and M. This uses universal PV₁, NOT an arbitrary existential-induction theory or closure under additional functions of T.

**Claim.** H⊨Valid(e*) ∧ ∀w ¬W(e*,w).

Suppose instead w∈H passes W. By the definition of H choose the actual standard finite term t with t^M(e*)=w. Compile this term once into a fixed actual meta-code c_t, as L65/L436/E461. There are standard a_t,j_t such that for |e|≥j_t the code is in the prescribed list and its returned output equals t(e) within B=(|e|+2)^a_t. The code inclusion and simulation agreement are verified in PV₁ by the fixed-code compiler and charged polynomial bounds. Since M satisfies PV₁ and the type gives |e*|≥j_t, the actual bounded interpreter trial c_t on e* returns w. Open W is true in M because it was true in H; hence this trial passes. But F_(a_t)(e*) is a clause of the type. Contradiction. Consequently no element in H provides an actual native witness at e*. The exact Z32 equivalence gives H⊨¬L₂.

This is more precise than obtaining independently failing selectors in different models: all ordinary polynomial-time PV computations and their finite compositions on the **same** original marked machine are trapped simultaneously, so every element in the whole one-generator domain is covered. A single bad canonical clock is not enough. Nor has the verifier been changed to one fixed challenge menu or a syntactic proof guard. If M satisfies L₂, its witness at e* must lie outside H; the construction does not require, assert, or rule out that possibility. In particular a witness of polynomial bitlength in |e*| need not belong to H: the PV term substructure is generally much smaller than the length-polynomial cut of M. No claim is made that H is initial or elementary in M. Sizes of elements alone do not identify the term hull.

The converse is exact at the bare endpoint (assuming standard truth of L₂ only to ensure the unbounded-length requirement). If PV₁⊬L₂, completeness gives M⊨PV₁ with a legal e* having no W witness. Every fixed clock enumeration and first-passing selector is a PV computation at this e*. If any F_a(e*) failed, that actual PV first-passing computation would give a W witness, contradiction. Also |e*| cannot be bounded by any fixed standard j: by the finite verified hardwired records and finite case analysis above, a valid code within that bound has a W witness in every PV model. Hence M,e* realize (*). Restricting to H again preserves the failure. Under standard truth, these are equivalent:

    bare PV₁⊬L₂;
    no fixed exact-length clock tail C_(a,j) is PV₁-provable;
    (*) is consistent over PV₁;
    a (countable) one-generated model H⊨PV₁ has its legal generator
        e* with no actual W witness.

The final condition implies bare nonproof simply by soundness. The usual P≠NP premise adds conditional independence by standard truth and soundness, not via a semantic assertion that no true FP refuter exists. The term hull countability is external, because its terms are finite standard strings; no claim of effective decidability of its elementary diagram is made.

## 3. Ambient criterion and exact limitations

For an arbitrary stronger ambient T, the same proof gives a useful sufficient route: if every fixed tail C_(a,j) is unprovable in T, one can build the bare countermodel inside a model of T by extracting just the one-generator PV substructure. One could therefore search for a convenient ambient algebraic/analytic model with a sequence of fixed clock counterexample constraints; one needs finite consistency for every finite exponent/threshold maximum, rather than a direct global perfect-table model. To verify a proposed ambient construction, each exponent may use a separate model, but each must satisfy the actual open F_a at the required length; compactness and monotonicity perform the simultaneous transfer. Merely producing distinct candidate failures, or an input outside all *currently tested* finite seed menus, will not do.

If T is allowed to prove positive eventual coverage by some particular FP selector, the hypothesis fails. This is especially relevant under external EF optimality plus true selector: that premise does not itself give a PV proof of C_(a,j), but an ambient theory adding the true correctness axiom for that actual selector certainly does. The equivalence for T=PV is simply an exact intrinsic model criterion, not a proof of consistency of (*). It provides a target in which adding unverified true universal axioms can destroy the bad type, rather than treating them as harmless arithmetic background. Also one cannot assert the stronger desired property “ambient model of PV+L₂ realizes (*)” without a separate relative consistency argument, since PV+L₂ may prove some fixed C_(a,j) even when its universal consequences have not been characterized.

All finite clauses are direct original-machine clock checks; none is an invented consistency predicate or a restriction on the challenge witness output. The term-hull proof requires no proof-length bound, EF optimality/automatability, proof-system soundness beyond ordinary first-order logic, or totality of variable exponent powers. Its key remaining obstacle is to realize the actual all-program clock-failure constraints over a suitable ambient theory. PI195's true FP-refuter world makes these constraints fail for all sufficiently large ordinary inputs for one fixed a. That is not a contradiction to nonstandard realizability over bare PV₁, but rules out using ordinary true-model large-input examples as a substitute. The original unrestricted bare PV₁ nonproof remains open.
