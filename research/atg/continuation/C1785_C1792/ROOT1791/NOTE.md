# ROOT1791 — Exact fixed-checker equivalence to fixed-polynomial EF nonproof; guarded-safety barrier

R1781 gives a one-way reduction from Oliveira 5.14 to the general existential-code fixed-external-degree coNP statement. Here we identify the exact converse **for fixed checkers with a PV-provable feasible safety guard**, including arbitrary represented paid parameters. This gives a clean diagnostic: a positive model circumventing Oliveira 5.14 (if every fixed-degree EF lower-bound sentence were provable) must use genuinely model-relative soundness not captured by any such fixed certified guard, even if its code is nonstandard. We also obtain a distinct EF-only conditional independence statement with **bare P≠NP** as its complexity premise via the earlier L1614 negative anchor. None of this proves the open EF premise, or an unconditional fixed-degree model.

## 1. Statements: all exponents external standard

Use the ordinary same syntactic propositional-formula/EF encoding as R1781. Write Taut(H) for the absence of a genuine marked falsifying assignment; all formula legality guards included. EF(H,π) is the genuine fixed ordinary extended Frege proof checker, sound in PV. Define

    Ψ_k = ∀x ∃H [Legal(H) ∧ |H| ≥ |x| ∧ Taut(H)
                       ∧ ∀π (|π|≤|H|^k → ¬EF(H,π))],

    E_K = ∃p ∀H [Legal(H) ∧ Taut(H) →
                    ∃π (EF(H,π) ∧ |π|≤ (|p|+|H|+2)^K)].

The first is the fixed-power version of the KP89/Oliveira lower-bound sentence. It is equivalent, with the harmless +1 length cutoff convention, to the numeric-order threshold formulation of Oliveira if marked words are used. The second fixes the standard EF checker and a standard power K but allows one represented parameter p whose actual length is charged inside the proof cap. In standard arithmetic the scheme “E_K for some external K” is equivalent to EF being polynomially bounded; an individual precise K can be sensitive to coefficients. It is NOT conventional NP=coNP in standard truth (NP=coNP does not assert EF itself is p-bounded). Its positive model suffices for the general parameter-paid N_J^safe for suitable fixed J by the genuine EF-code mode and ordinary trace interface in R1781/D1785. All exponents below fixed externally, not represented varying degree parameters.

### Theorem 1 (literal two-way cross-degree reduction)

For every fixed k≥1 there is fixed K(k) such that

    PV₁ ⊢ ¬Ψ_k → E_K(k).

For every fixed K≥1,

    PV₁ ⊢ E_K → ¬Ψ_(3K).

Proof of first: ¬Ψ_k means some cutoff x such that any legal tautology of length≥|x| has an EF proof with length≤|H|^k. If numeric-order version, take strict |H|>|x| instead. Let p=x. For arbitrary legal taut H, make explicit padded H'=H∧(t_1∧...∧t_m) using tautologies, where m chosen by ordinary FP so |H'|≥|p|+1 and |H'|≤B^b for B=|p|+|H|+2≥2 and fixed b (absorb coefficient). Taut(H') follows from actual padding evaluation, and an EF proof of H' gives EF proof of H via genuine conjunction projection, with length≤A(|H'|+|π'|+|H|+2)^c for fixed A,c. Given |π'|≤|H'|^k, choose universal fixed K depending on b,c,A,k; e.g. absorb coefficient into added exponent and use |H'|+|π'|+|H|+2≤3B^(bk). Ordinary PV proves these actual fixed polynomial bounds and padding/proof projection; no arbitrary existential witness selection is needed. Thus E_K holds with p. Proof of converse: if E_K with p, let x be an explicit word of length≥max(2,|p|), e.g. p with fixed marker extension. For H of length h≥|x|, the paid base |p|+h+2≤3h≤h³. The E_K proof length is therefore ≤h^(3K), contradicting the universal existence of such EF-hard H in Ψ_(3K). In numeric-order version take threshold x' so all H≥x' have at least this length. Both transformations are ordinary fixed-power arithmetic. ∎

### Consequences at the metalevel

For any consistent first-order T extending the actual PV proof interfaces, by ordinary completeness:

    (∃ external k≥1, T ⊬ Ψ_k)
       iff
    (∃ external K≥1, Con(T + E_K)).

The ⇐ direction is genuinely a converse for the paid *fixed EF checker* version, unlike for arbitrary N_K^safe. Neither direction interchanges object-level and external degree quantification. The phenomenon is consistent with KP89's theorem about nonproof of the superpolynomial sentence: that theorem cannot give a single fixed external k.

Moreover if T is ordinary PV₁, U_FP or another suitable standard-true universal-open theory containing the same proof interfaces, L1614's construction under P≠NP provides a model of T refuting EVERY E_K: a represented legal raw banked A has no represented assignment and no represented EF refutation, so H=¬A is internally taut but has no represented EF proof at any length. One only needs L1614.1's actual FP term-hull diagonal, not the stronger cofinal saturation, and the fixed raw negation/proof relation equivalence. This uses the earlier assumptions exactly: genuine fixed checker sound in standard arithmetic and the uniform witness/Bank compiler, actual raw legal inputs. Enumerate all fixed FP term candidates for SAT witness or EF proof; any finite list deciding every instance gives P=NP, so choose increasing hard inputs and take term hull of the packed banks. Their absence is represented negative, regardless of ambient truth. This model refutes E_K even if actual EF happens to be p-bounded.

Therefore, under P≠NP plus the single named assumption T⊬Ψ_k for some fixed k (and fixed interfaces), there exists K for which E_K is independent of such T. The standard complexity premise is bare P≠NP, not NP≠coNP. The additional premise remains precisely the open EF nonproof. This is **EF boundedness only**, not independence of general N_K or conventional P=NP. For general N_K standard actual NP≠coNP, or the alternative ROOT1711 OWF/NP⊄P/poly, supplies negative model; P≠NP alone does not by this argument. No assertion for arbitrary stronger T whose axioms need not hold in the L1614 hull.

## 2. Boundary for arbitrary fixed verifiers, including represented safety parameters

Let C(p,H,z) be any fixed ordinary polynomial-time certificate checker for tautologies (equivalently a fixed UNSAT checker on raw CNF with checked tautology conversion). Suppose for a fixed ordinary FP guard G(p,a), with explicit witness parameter a, PV proves its uniform safety conditional on this guard:

    ∀p,a,H,z,w [(G(p,a) ∧ C(p,H,z) ∧ Legal(H)) → TrueOn(H,w)].

This permits the safety certificate a to be arbitrarily large; it need not fit the original paid p cap. Define Q as the ordinary Cook–Reckhow proof system that accepts either a genuine EF proof, or a framed (p,a,H,z) whose G and C pass, and returns H (else fixed tautology). Q is total FP, surjective onto TAUT due EF fallback, and its ordinary PV soundness theorem follows by cases from EF soundness and the displayed fixed universally proved guard implication. No soundness for arbitrary input source proofs is presumed. By Cook's PV-provable p-simulation theorem, there is fixed FP translation S of Q-proofs into actual EF proofs, with PV-provable correctness and fixed polynomial output size in the framed input. Primary references: Cook, *Feasibly Constructive Proofs and the Propositional Calculus* (1975), Theorem 5.5/5.6, [author paper copy](https://www.karlin.mff.cuni.cz/~krajicek/cookpv.pdf); Li, *On the Time Complexity of Feasible Proofs*, [ECCC TR25-187](https://eccc.weizmann.ac.il/report/2025/187/download/), §3 Theorem 3.2 and §8.3 Lemma 8.3, indexed primary text. Use the PV-provable version, not merely the external standard p-simulation of ordinary proof systems.

If a model M of PV contains p,a satisfying G and C is complete on all model-internal tautologies with certificates |z|≤(|p|+|H|+2)^K for one external K, then M satisfies E_J for one external fixed J. Indeed pay p'=(p,a) using actual FP framing; the actual Q proof construction and translation S produce EF proof whose width bounded by a fixed polynomial in |p'|+|H|+|z|+2, hence by (|p'|+|H|+2)^J after increasing the external exponent. For raw UNSAT verifier C use a standard actual Cook/negation compilation H→F_H for ¬H, polynomial in |H|, with ordinary witness projections and EF tautology/negation identity as needed. The conversion also has fixed polynomial overhead. The proof of EF simulation should be used in that exact verified checker presentation; otherwise formulate directly on tautological inputs. This yields ¬Ψ_(3J) in M by §1. It works with arbitrary p,a represented in M (possibly nonstandard). A universally PV-sound fixed C is the special case G=true,a=empty.

Thus the existence of a model with a complete fixed-external-degree checker whose **chosen safety is certified by a fixed PV-provable guard** is equivalent at the scheme level to nonproof of some Ψ_k, up to degree adjustments and standard encoding/trace interfaces. Converse uses the ordinary EF checker and G=true together with §1. In particular if PV proved every Ψ_k, then no PV model could have such a positive checker, regardless of how large its safety parameter or paid padding. A successful positive N_K model in that hypothetical situation would have to have genuinely model-relative safety lacking any represented instance of any fixed FP guard whose soundness implication PV proves. This also applies even if its chosen program code e is nonstandard: take C to be the one fixed ordinary universal Eval relation, charge the actual e as part of p, and regard its explicit accepted computation record as part of z. A fixed FP guard G(e,p,a) with a PV-provable all-record soundness implication would then give the very same simulation. For standard e one could instead specialize the fixed checker and prove a guard just for that e. Nonstandard code by itself is not a way around the barrier. One cannot replace guard existence with “M thinks C is globally safe”: doing so would remove exactly the uniform feasible proof of Q soundness, and Cook's simulation theorem does not apply to arbitrary model-relative safety. This is a structural reason why the prior signature/authority constructions may be genuinely different from standard provably sound proof systems and why R1781 only obtained a one-way implication for arbitrary N_K^safe.

This is an elementary cross-degree equivalence and a guarded extension of the classical provable-soundness simulation criterion (not a novelty claim about Cook's theorem). It helps identify the exact necessary premise for the EF-fixed-code route, and narrows what could evade that premise in the more general model-relative verifier route. No inference of Ψ_k nonproof from mainstream complexity hardness.

## 3. Verification

Equiv.lean checks the local quantified transformations with explicitly supplied verified padding/proof simulation/bound hypotheses, plus the omitted-anchor refutation. All 4 declarations axiom-free in Lean 4.26.0. check.py checks 21,600 paid-padding and 13,992 eventual-absorption integer instances. These are finite/proof-schematic checks, not a mechanization of ordinary PV derivation, Cook's theorem, or the previous model construction. No commit or push.
