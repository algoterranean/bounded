# L778 — Exact SAT-negative extension criterion, recursive saturation, and relative reflection limits

Dependencies L755, E758/E765, L762/L771, L692, L660, D756. Goal: conventional all-input ordinary polynomial SAT decision, not acceptance alone. New results: a **necessary and sufficient model-theoretic preservation criterion** for conventional TotalDec consistency, after L771 normalization; the negative closure condition is only one existential formula, not full existential closure. Recursive Π₁ saturation suffices. An equivalent criterion uses a complete theory whose models preserve SAT under extensions into the specified universal Skolemized decision-acceptance theory. This is an exact route but not its fulfillment. It also clarifies why relative uniform reflection must not include its own enlarged soundness theory naively.

## 1. A universal Skolemization of the *full decision* acceptance condition

Let T denote actual bare PV₁ (L692 exact universal presentation) or sorted universal VPV with the actual conservative TV⁰ checker language. Keep genuine marked raw native F (all strings in sorted convention), actual SAT(F):=∃a V(F,a), original D400/D408 ordinary deterministic YES/NO model, and actual R630 in-clock first affirmative trace checker

    AY(A,D,F,H)

where H packages actual elapsed tally and complete first-terminal YES trace, and D represents ordinary degree d. All actual checker conditions are formed open in the chosen universal language. Write

    Acc(A,D) := ∀F genuine [ SAT(F) ↔ ∃H AY(A,D,F,H) ],
    Miss(D) := ∀U(|U|≥1 → O(2,d,U)).

Decision acceptance soundness, unlike genuine verified search, needs a separate witness provision: a supplied YES trace alone does not syntactically include a satisfying assignment. To get a universal theory with exactly these old-language models, use **two** fresh functions h_+,h_s and fixed constants A,D:

    S_dec = T + d≥1 + Miss(D)
            + ∀F,a [V(F,a) → AY(A,D,F,h_+(F,a))]
            + ∀F,H [AY(A,D,F,H) → V(F,h_s(F,H))].

Guard by genuine marked F in all applicable clauses (AY and V can include this actual guard). Each guard is genuine open; on nongood or ineligible keys default dummy is allowed. h_+ can be arbitrary choice of actual affirmative trace, and h_s arbitrary actually verifying assignment on affirmative trace key. These are Skolem functions, *not* asserted FP or bounded-length algorithms. S_dec is universal and consistent: L755 supplies verified-search acceptance+Miss in one model, L660 gives actual decision acceptance at a rescaled d'≥d and monotonic Miss, then choose h functions by their actual witnesses. Conversely the two axioms give the indicated complete ordinary decision acceptance truth implications directly. Every actual T model with Acc(A,D)+Miss(D), including any normalized total model from L771, expands to S_dec by making these choices for all actual keys.

For a model Mhat⊨S_dec define the precise **SAT-negative closure** property:
for every genuine marked F in its domain with Mhat⊨¬SAT(F), no S_dec-extension (embedding in the full expanded language preserving A,D,h_+,h_s) has SAT on that same old F. This is only the negative closure of *one* old-language existential formula. An e.c. S_dec model has it, but we do not require existential closure for other formulas or arbitrary expanded language witnesses.

## 2. Exact finite-diagram certificate extraction with both choice functions

Suppose Mhat⊨S_dec has SAT-negative closure, and let F be one internally negative marked input. Since no S_dec-extension makes F positive, S_dec + full quantifier-free diagram of Mhat + SAT(c_F) is inconsistent by the usual embedding characterization of the full atomic/negated-atomic diagram. Compactness gives a finite conjunction δ of its signed open diagram formulas already forcing ¬SAT(c_F). Replace every finitely used diagram name other than the fixed theory constants A,D and the selected F name by a parameter variable p; replace c_F by free variable F. Deduction/generalization gives a finite standard theorem

    S_dec ⊢ ∀F,p [δ(A,D,F,p;h_+,h_s) → ¬SAT(F)].

It is true that δ holds at the selected actual Mhat input and some actual tuple p. No proof-length bound, formalized syntax truth, or internal reflection asserted.

Flatten **both** h functions from this one fixed δ. Enumerate all h_+,h_s subterms jointly in strict subterm-first order, even occurrences inside substituted argument terms of the other function. Replace each with a fresh output variable C_i, yielding genuine old-language terms for both arguments of its corresponding evaluated key K_i:
- h_+ key (F_i,a_i), output H_i: include V(F_i,a_i)→AY(A,D,F_i,H_i);
- h_s key (F_i,H_i), output a_i: include AY(A,D,F_i,H_i)→V(F_i,a_i).
The argument terms may use earlier C_j but no later choices. Include all equal evaluated-key congruence conditions *for each function separately*, requiring C_i=C_j whenever same function and both argument coordinates agree. Include δ_flat. Let R_δ(A,D,F,p,C) be this fixed genuine open conjunction, with all actual data lengths charged. Pack p,C as one certificate via fixed constructors when convenient. Both old affirmative and negative checker relations here are actual formed open predicates.

**Soundness:** in any old-language model of T+Acc(A,D)+Miss(D) satisfying such a certificate, the finite assignments to both h functions are well-defined by congruence, and all guarded choices already satisfy their respective actual witness tests wherever the guard true. For any remaining h_+ key with V true, Acc supplies a genuine affirmative trace; for any remaining h_s key with AY true, Acc soundness supplies a genuinely verifying assignment. Extend each finite partial map arbitrarily on guard-false keys and by such actual witnesses on remaining guard-true keys. No simultaneous choice dependency in source axioms (their guard arguments refer only to their key and original checker, not fresh other h results), so both maps extend consistently. A finite induction over the joint flattened subterms verifies original δ. The resulting S_dec-model satisfies the finite theorem, hence ¬SAT(F). This proves conditional soundness of R_δ by ordinary completeness, not by variable-code proof reflection. In original Mhat the actual h choices and finite parameters provide its R_δ certificate for F.

Enumerate externally all fixed finite standard δ and genuine S_dec derivations of the displayed implication, and their corresponding genuine flattened R_δ. Countably many; for recursive bare S_dec presentation they are recursively enumerable by enumerating actual finite derivations and flattening syntax (no internal proof soundness checker). Every negative in a SAT-negative-closed model has one such certificate.

**Exact extension test (any S_dec model, not necessarily closed).** An actual marked F has no certificate from this family iff some S_dec-extension makes F SAT. If no extension exists, finite-diagram compactness just proved supplies a certificate in the given model. Conversely a genuine R_δ certificate is an open old-language condition preserved under embeddings, and every S_dec-extension preserves the designated Acc+Miss; conditional soundness prohibits an actual SAT witness in that extension. This decides only extension possibility relative to the full S_dec theory, not standard satisfiability or decidability of the finite-proof family.

## 3. Recursive Π₁ saturation suffices; necessity via normalized total model

Suppose the old reduct of a SAT-negative-closed S_dec-model realizes every finitely satisfiable **recursive Π₁ type** over its fixed A,D parameters. Then finitely many R_δ schemes suffice for every internally negative raw input. Otherwise the type

    Mark(F), ¬SAT(F),
    ∀p,C ¬R_δ(A,D,F,p,C)   for every enumerated standard δ proof

is finitely satisfiable in the old model. Every formula is open or universal open; the type is recursively enumerable in the genuine recursive source presentation. Ordinary recursive saturation suffices: enumerate the type in stages, take cumulative finite conjunctions of formulas enumerated so far together with a tautological canonical stage tag (e.g. numeral i=i in fixed syntax). The set of such cumulative formulas is recursive by recomputing its extracted i stage; has same realizations and finite satisfiability. Even only recursive Π₁ saturation is enough, using a universal block over the finite conjugate of universal formulas at each stage (and tag). This does not internally evaluate or reflect the enumerated proof codes. A realization F would be negative with no certificate, contradicting closure by §2. Thus finite subcover, and tagged union of that finite fixed list of actual FP verifiers globally captures ¬SAT in this model. L771 §3 (decision-acceptance+Miss existential certificate collapse) gives conventional TotalDec.

**Exact consistency criterion.** For the precise old length-degree and flat binary-numeric conventional statements of L771 (and its exact sorted binary variant when used),

    Con(T+TotalDec)
      iff there is S_dec-model with SAT-negative closure
           whose old reduct is recursively Π₁-saturated over A,D.

Reverse just proved. Forward: take any T-model of TotalDec, apply L771's genuine normalization cut/binary dichotomy to obtain A,D with both ordinary TotalDec(A,D) and Miss(D); expand to S_dec by actual choice. Pass to a countable elementary submodel containing the designated constants (if needed) and then a countable recursively saturated elementary extension in this countable recursive expanded language, via the ordinary successive realization of finitely satisfiable recursive types in elementary extensions. Or use arbitrary full countable saturation if no effective axiom presentation assumed. The old reduct is recursively saturated (recursive old-language types are expanded-language ones); crucially **TotalDec at the designated A,D is an old first-order property**, retained in elementary extension. Now every internally negative F has an actual correct represented terminal NO trace in clock. If some S_dec-extension made that old F SAT, the trace stays a genuine NO by open preservation and h_+ gives an actual eligible YES trace for a new verifying assignment on the same raw F. Native common-prefix determinism and terminal freeze exclude both first terminal YES and actual earlier/later NO. Therefore no such extension exists: SAT-negative closure remains too, for *all* elements of the saturated model. This establishes necessity without asserting that elementary extensions of arbitrary e.c. models remain e.c.

This is stronger as a model-construction equivalence than the earlier sufficient e.c.+Π₁ criterion for search. Full e.c. is unnecessary, and the decision Skolemization plus normalization make the weaker condition exactly necessary as well. It does not show a model satisfying that conjunction exists merely because S_dec is consistent. E.c. models of S_dec exist by universal theory model construction and have the closure part; recursive saturation in a way retaining even this one negative closure remains the unresolved coexistence.

## 4. Equivalent localized elementary-preservation criterion, avoiding explicit saturation

The same exact consistency criterion can be phrased with **one complete theory** rather than assuming saturation:

    Con(T+TotalDec)
      iff there exists a consistent complete first-order C extending S_dec
          such that every embedding of a C-model into an S_dec-model
          preserves SAT on its old marked raw inputs in both directions.

Positive direction automatic by existential witness preservation; only no negative-to-positive transition matters. Equivalently one S_dec-model has the property that every elementary extension of it is SAT-negative-closed wrt S_dec.

Forward: from normalized total model choose C its full elementary theory in expanded language; every C-model still satisfies TotalDec(A,D), so the genuine old terminal trace argument of §3 yields preservation. Reverse: choose some C-model or the hypothesized model M. If no finite R_δ family covers its negatives, the finitely satisfiable no-certificate type above realizes in an elementary extension N via ordinary compactness with elementary diagram (no full saturation assumption). In N its new negative F has no certificates, so §2 gives an S_dec-extension making it positive, contradicting the preservation property of C or of all elementary extensions of M. Thus finite cover in M yields ordinary TotalDec by L771. The equivalence of the two formulations (complete C vs every elementary extension) follows by embedding any elementarily equivalent model and M in a common elementary extension, via compactness of their elementary diagrams; if an element in the former has an S_dec extension making it positive, absence of R_δ certificate transfers by elementary embedding into the common extension, and §2 forces failure there as well. Alternatively, if every elementary extension of M is closed, the compactness finite-cover argument proves M total at some code, which may re-designate a normalized total witness to obtain a complete theory with designated total A,D. For the literal same designated A,D, a finite R_δ cover is itself elementary; every C-model has it, and its conditionally sound certificates preserved under S_dec embeddings prevent all SAT upgrades. Thus no change of parameters needed.

This is a localized Robinson-style formula preservation criterion. It does not assert existence of a model companion, need all formulas preserved, or rely on standard equivalence. It isolates why e.c. models alone insufficient: if a complete theory of one e.c. model permits a new negative/no-certificate type in an elementary extension, that specific extension is not SAT-negative-closed, despite the designated ordinary acceptance remaining internally valid. A proof that some complete extension of S_dec makes negative closure elementary for this one formula would settle conventional consistency. No such proof here.

## 5. Related limit of self-inclusive truncated reflection

L771's conditional truncated reflection route properly used a checker of finite proof descriptions from a **fixed base S_can**, and required coexistence of e.c. for that base and a nonstandard sound cutoff. A tempting modification is to take the existential closure relative to the strengthened theory containing Sound itself, and then demand its finite diagram proofs be recognized by the same checker. The following explicit conditional self-reference obstruction explains why that cannot simply be achieved by including all standard proof descriptions of that strengthened theory. This is not an obstacle to ordinary (base-theory) truncated reflection, and requires the stated uniform fixed-template trace/evaluation property.

Suppose a recursive explicit theory S^+ extends the appropriate S_can or S_dec, adds a cutoff constant C with |C|>k for every standard k, and includes:

    ∀z,F,c,a [ |z|≤|C| ∧ R(z,F,c) → ¬V(F,a) ].

Here R is a fixed genuine FP checker of supplied certificates intended to handle proof descriptions z from **S^+ itself** of sentences ∀F,p(δ(F,p)→¬SAT(F)), with δ flattened to an actual old FP matrix and parameters including the designated constants. Assume a genuine syntactic proof-description predicate Proof_{S^+}(z,t) for such explicit derivations. Additional required implementation property: for each fixed standard open template δ with no new h subterms (such as the diagonal template below), with conclusion code t of its universally closed implication, whenever Proof_{S^+}(z,t) and actual δ(F,p) hold, a genuine R certificate with this very z exists in S^+. This uniformity is **only in variable proof code z for a fixed conclusion template**, not arbitrary nonstandard formula evaluation. It follows if the actual explicit syntactic checker is a genuinely proved fixed FP operation on z and translator/evaluator has verified supplied-parameter simulation at that fixed conclusion. If this variable-proof-code property is missing, this obstruction does not assert it for free. Assume for actual standard accepted proof descriptions the finite syntax-check computation is provably correct on its numeral.

Take a known ordinary positive raw formula F0 (empty conjunction, with internally verified literal empty witness). Standard syntactic diagonalization can be performed on an **open** template because the only self-reference required is a numerical syntax-code term. Let Diag(t) be actual FP code substitution on finite formula syntax (replace designated numeral-variable by the actual numeral t in template code t). Form fixed template

    ψ(u) := ∀F,q [
         (F=F0 ∧ |q|≤|C| ∧ Proof_{S^+}(q,Diag(u)))
          → ¬SAT(F) ].

Let s be its actual standard code and θ=ψ(numeral s), so Diag(s) is the literal standard code of θ by a concrete ground syntax computation. Its open antecedent δ(F,q) contains no h; θ is an ordinary eligible proof-description conclusion. Under the assumed fixed-template implementation property, in S^+, δ(F,q) implies that **using z=q** and p=q gives a genuine R(z,F,c) certificate: syntactic proof of that very standard θ is valid by δ, evaluator for its fixed antecedent yields true by δ, all requisite actual supplied parameters/evaluation trace exist. (The definition of R permits additional actual framed transcript fields, irrelevant for this open δ.) The cutoff holds by δ, so Sound yields ¬SAT(F). Thus S^+ proves θ by ordinary generalization, and there is one actual standard finite proof description z0 for θ in S^+.

Concrete syntax computation gives Proof_{S^+}(z0,code θ) in the arithmetic base. The cutoff axiom covers this standard proof description z0. Therefore δ(F0,z0) holds in S^+, and θ yields ¬SAT(F0), contradiction to its known actual witness. Consequently such a **self-inclusive** theory with the indicated fixed-template verification property cannot be consistent. If translation/proof coding is only trusted for each fixed *standard proof code* but not arbitrary variable proof code of that fixed conclusion, the derivation of θ is precisely the missing uniform step, and this argument does not claim inconsistency. No new general reflection theorem is used.

This conditional obstruction is why the earlier L771 reflection route deliberately keeps its proof enumeration of the **base theory** S_can, not of the new soundness theory itself. E.c. of a stronger theory may yield finite diagram proofs using its added reflection constraints, but these are not covered by the old sound checker; enlarging checker soundness to the stronger theory without changing the modeled coverage is a substantive self-reference problem. It offers no nonproof of conventional TotalDec and does not establish the assumed verification construction for recursive PV proof syntax.

## 6. Remaining target

The precise new model objective is existence of one recursively Π₁-saturated S_dec model with SAT-negative closure, equivalently a consistent complete extension with localized preservation of SAT relative to S_dec extensions. It is genuinely necessary and sufficient for the original total-model consistency in the exact normalized ordinary formulations, not merely an artificial sufficient model class. Existing L755 ensures S_dec consistency, and ordinary e.c. models supply negative closure, but there is no demonstrated way to get the weaker saturation plus closure together. Truncated base-theory proof-description soundness coexisting with closure remains a possible alternate certificate resource, subject to genuine source/checker verification and the reflection limit just explained. No unconditional conventional P≠NP independence theorem.

## 7. A concrete recursive finite-signature model-theory obstruction to automatic coexistence

The missing e.c.+recursive Π₁ saturation step cannot be justified by a general theorem even for one existential predicate and a simple recursive universal theory. This independent abstract counterexample is not a PV/SAT model and is not evidence that the specific S_dec lacks such a completion.

Use finite language with unary function f, unary predicate P, binary relation R. Let U have the recursive universal axiom family, one for each ordinary n≥0,

    ∀x,y [P(f^n(x)) → ¬R(x,y)].

No other axioms. Models clearly exist. In any e.c. U-model, if an element x has P(f^n(x)) false for all ordinary n and no R-successor, extend by a fresh element y (f(y)=y, P(y)=false) and set R(x,y)=true, leaving every old operation/relation unchanged and all other new R-pairs false. Since x's entire ordinary f-orbit is unchanged and no P appears there, this obeys every universal axiom; all other old or new elements trivially keep their old constraints. The new existential R-successor contradicts e.c. Hence every R-negative element in an e.c. model has P(f^n(x)) for some ordinary n.

On the other hand every e.c. model realizes, for any ordinary finite list of indices i and an index m outside that list, the finite open pattern P(f^m(x))∧∧_i¬P(f^i(x)). Add a fresh infinite f-chain with P true exactly at its m-th node, all its R-pairs false, to obtain a U-extension with that pattern; e.c. pulls the finite existential pattern back into the model. The axiom at m then makes its realizing x R-negative. Consequently the recursive Π₁ type

    ∀y ¬R(x,y),    ¬P(f^n(x)) for all ordinary n

is finitely satisfiable in every e.c. model but realized in none. U is universal and recursive and its language finite, yet it has no e.c. model recursively Π₁-saturated even for this very specific single negative existential formula. One can force the *localized* failure too, without e.c. existence requirements. Enlarge the finite signature by constant c and unary g, and add the genuine recursive closed universal requirements P(f^m(g^m(c))) and ¬P(f^i(g^m(c))) for every ordinary m≥0 and 0≤i<m. This theory is consistent: interpret g^m(c) as distinct roots of disjoint infinite f-chains, with P true only at depth m on chain m; define R empty and g arbitrarily off the root chain. In **every** model, the named root g^m(c) realizes the finite negative type for any specified i<m, by axiom m giving R-negativity. Any element with all P(f^n(x)) false admits an extension adding an R-successor by the same fresh-element construction (old f/g/c values and closed axioms remain untouched; define g(y)=y for the new point). Therefore every model that is merely R-negative-closed wrt this enlarged universal theory must omit the recursive Π₁ type, though it is finitely satisfiable in every model. No complete extension can have all its models R-negative-closed either, since ordinary elementary saturation realizes that type. This strengthened example shows the localized condition itself is not automatic for general recursive universal theories. It illustrates the actual kind of model-theoretic failure that the earlier blanket saturation argument would have to exclude. It does not transfer to S_dec, whose particular arithmetic, actual traces and conditional negative scheme family are different.
