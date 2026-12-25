# Z697 — exact universal presentation of the selected bare PV₁ theory

**Result:** explicit universal root families, including inherited sharply bounded IND of base T₂^0, recover the whole actual Jeřábek Def2.2 PV₁ presentation. Every added root has a concrete paper PV proof via formed symbols and open induction; conversely the roots yield every original axiom by first-order logic. Thus a cofinal enumeration of these roots suffices for the exact ground-term type reduction; enumerating every arbitrary PV theorem as an input axiom is not necessary for completeness. This is a source-presentation theorem, not fixed-L₂ nonproof or a new general universalization novelty claim.

## 1. Source and exact target

[Jeřábek 2006 Def2.1, pp.2–3; Def2.2 p.3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2): base L={0,S,+,·,msp,len,#,≤}; T₂^0 contains finite open arithmetic axioms **and Σᵇ₀ (sharply bounded) successor IND in L**. PV₁ in LPV contains T₂^0, prior-formed term and guarded bounded-notation-recursion equations, and open PIND in LPV. Theorem4.8 establishes genuine definitional extension of T₂^0 and proves open PIND (characteristics of open formulas, §4; [pp10–11](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=10)). Thus bare Def2.2 can't lose either inherited base IND or expanded-language PIND. His warning p.3 about sparse base axioms not necessarily bootstrapping without induction forbids silently borrowing arbitrary base arithmetic when constructing equivalent universal theory.

[Buss survey §4.3](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf#page=21) gives known universalization via transition finders for T₂^i; [KPT91](https://msekce.karlin.mff.cuni.cz/~krajicek/kpt.pdf#page=1) underpin universal witnessing. Here exact source-specific construction below is enough. We use genuine PV proofs of roots in forward direction (including original IND/PIND allowed, transparently), and only pure logic plus those universal roots in reverse. No appeal to arbitrary conservation; no true-but-unproved arithmetic facts.

## 2. Boolean characteristics — including sharp existential quantifiers

For atomic L_PV terms use actual formed equality/order Boolean functions Eq606 and LE606 (or canonical structural aliases). Their universal roots state Boolean range and exact equivalence to numerical equality/order; obtain by actual L612 elementary arithmetic/bit-helper proofs in PV. Composition of actual Boolean operations yields characteristic α∈{0,1} for each open formula with proof by syntax. Include primitive Boolean/equality/order correctness roots or equivalently per-formula universal open correctness roots, all genuine PV theorems. This recovers Z689 transition-certificate construction for **every** L_PV open A, not just a few observer-specific formulas.

Extend recursively to a fixed base-language sharply bounded formula. For ∃u≤|t(p)| β(u,p), t is independent of bound variable u by definition. Assume formed characteristic α_β∈{0,1} already compiled for inner formula. Define new actual notation-recursive witness scanner w(p,y) with bound |y|+1. At base:
    
    w(p,0) = if α_β(0,p)=1 then 0 else 1.
    
At positive child x=2y or S(2y), parent depth j=|y|:
    
    if previous z≤j then retain z          (already found)
    else if α_β(j+1,p)=1 then return j+1
    else return j+2                        (none-found sentinel).
    
Actual Def2.2 g, common h0=h1 and b formed by prior terms. For legitimate edges |child|=j+1; every selected value ≤j+2 by literal prior bound and arithmetic. Thus guards discharge (base as well). No unbounded loop in a standard FP evaluator: exactly |y| updates, and each α_β on an index of short length and known parameters has fixed FP complexity.

Two concrete **universal open roots**, not a bounded quantifier truth oracle:

    (W)  w(p,y)≤|y| ⇒ α_β(w(p,y),p)=1;
    (M)  [u≤|y| ∧ α_β(u,p)=1] ⇒ w(p,y)≤|y|.

PV proof of (W) by open PIND: found causes retention and earlier invariant; new witness is explicitly tested; sentinel makes antecedent false. For (M), open induction with u a free parameter: base u=0, child if u≤j invoke predecessor invariant and retention; otherwise u=j+1 by discrete order, so either already found or tested new true witness. All arithmetic identities are actual elementary PV facts (with base IND available for proof); no need for an internal proof of uniform truth for all arbitrary β codes. This is one finite proof template for each **syntactically fixed** β.

Define α_∃(p)=LE606(w(p,t(p)),|t(p)|), with universal Boolean/cmp bridge root. Then forward α_∃=1 supplies concrete w≤|t| and α_β(w)=1 by (W); reverse an arbitrary valid existential witness forces α_∃=1 by (M). Inductive syntax equivalence of α_β with β and pure first-order logic prove α_∃=1 iff ∃u≤|t| β(u,p). Universal bounded quantifiers compile via ¬∃¬. Boolean combinations and atoms handled as above. This proof is valid in any model of generated roots: (W),(M) universally quantified over actual p,y,u suffice even when |t| is nonstandard; there is no external traversal of nonstandard-many u. Thus every base sharply bounded φ has an actual formed characteristic α_φ and its **non-open** semantic equivalence derived from a finite collection of genuine open universal roots, one stage per quantifier subformula. No non-open equivalence is admitted as a ground root.

## 3. Ordinary successor IND via actual numeric interval binary search

Fix such α(x,p), either a compiled sharp base predicate or an open L_PV predicate characteristic. We need a deterministic transition witness with positive consecutive counterstep, not the notation-half counterstep of Z689.

For x≥1 use B=x#1, B>x, a represented integer 2^{|x|}; pack endpoints s=l+B*r with 0≤l,r≤x. Decode high via msp(s,|x|) and low via actual formed Slice606(s,0,|x|,Bound606(x,x),WorkClock606(x,x)), or equivalent fixed prior low-field FP helper. The latter uses actual bounded bit prefix construction, with chosen |WC| comfortably covering |x| and BB much larger than B². Actual pack/decode identities for fit fields follow from Jeřábek Lemmas3.1–3.3 bit/shift facts and L612/E613 actual low/packing proofs. This is not an appeal to a new unbounded power or generic subtraction function: use available term B and half midpoint. 
   
Actual new notation recursion I(p,x,y) starts at packed (0,x), bound B². Whenever r≤l+1 freeze, else take m=msp(l+r,1). If α(m,p)=1 retain upper r and replace lower by m, otherwise retain lower l and replace upper by m. Pack new endpoints. Both branches declared as fixed h0=h1 terms, using genuine Eq/LE/If, msp and field helpers. Actual bound holds on genuine search invariant; irrelevant malformed z in other contexts can be handled by literal guard (no claim every arbitrary corrupt state satisfies desired unguarded equation). At x=0 antecedent of transition theorem false, no search correctness needed.

Open PIND on y proves, under fixed parameter antecedent α(0,p)=1 and α(x,p)=0:

    0≤l<r≤x, α(l,p)=1, α(r,p)=0,
    I=pack(l,r),
    r≤l+msp(x,|y|)+1.

Base true since antecedent forces x≥1. If gap one, stable; otherwise midpoint strictly between endpoints, selects valid truth/falsity pair. New bound prove by elementary arithmetic without computing numeric high minus low: write L=msp(x,j)=2L'+ε, L'=msp(x,j+1), and l+r=2m+ρ, ε,ρ∈{0,1}. From r≤l+L+1, if replacing lower by m, 2r≤l+r+L+1≤2m+2L'+3, hence r≤m+L'+1 by integer discrete order. If replacing upper by m, 2m≤l+r≤2l+2L'+2, hence m≤l+L'+1. Fits l,r≤x<B and packed s<B² ensure guards discharge on each active step; invariant gives freeze stability. At y=x, |y|=|x| and msp(x,|x|)=0, so r=l+1 and r≥1. Define the formed term R_α(x,p) as high endpoint of I(p,x,x). The actual universal open transition root is:

    α(0,p)=1 ∧ α(x,p)=0
      ⇒ [R_α>0 ∧ R_α≤x ∧ α(Pred606(R_α),p)=1 ∧ α(R_α,p)=0].

Pred606 is actual saturated predecessor, with correct successor identity at positive arguments. The displayed proof establishes this as a genuine bare PV theorem. Conversely it implies ordinary successor IND of the predicate α=1 (if premise of IND held yet failed at x, it gives a positive actual counterstep whose predecessor is true and successor false). With §2 semantic equivalence, this yields inherited base sharp IND of φ. Non-monotone α is allowed: binary search maintains just endpoints with opposite truths, not monotonicity. Cost is ordinary FP in bit lengths because |x| iterations, endpoints at most x.

## 4. Actual sample formation, proof provenance distinction

Created `experiments/ground_stage/sharp697.py` building the sample sharp formula A(x,p): ∃i≤|p| (msp(p,i)=x), its actual witness scanner α and IND search using existing stream helper names. Actual `python sharp697.py`: exit0, 129 formed symbols/171 genuine Def2.2 schemas (original library 119/155). Digests:
- Sharp697W d64d34f9dea2e1a4c6ead89dc23127c54df68e4c399669fe2f017880a690e6ce.
- Sharp697A 4f04b11e6f69d8f00bc28cb8bf2437b1240efedccab86c3fbdd9e629ff2d136a.
- Sharp697I 9f32d91ab7f5367d7e950a3c1e984977c409d86a0d91de86cf00679eb31480f6.
- Sharp697R b00f75653e6effecbd5aebb1db82d22dac1c861239313a626905e5ea2a620bbf.

Script prints the actual (W),(M), char bridge and IND transition ASTs labeled **paper theorem, not machine-proof authenticated**. This checks formation, not arbitrary proofs. No root entered trusted theorem registry on syntax alone. Same direct syntax template generalized recursively in §2 works for all fixed sharp base formulas, rather than a universal truth function over arbitrarily coded formulas. This distinction avoids infeasible uniform evaluation of arbitrary proof codes.

## 5. Exact universal root presentation and Herbrand consequence

Let U have the whole *actual* LPV language and the following recursively specified universal axiom families:
1. Literal Def2.1 finite open arithmetic axioms (NOT the Σᵇ₀ IND schema here); all actual prior-formed Def2.2 term and guarded rec equations.
2. Genuine universal Boolean characteristic/range/atomic/helper roots needed in §2, fixed elementary arithmetic identities used in the actual certificates as desired (all actual PV proofs). For each base-L sharply bounded formula, recursively generated (W),(M), Boolean/char bridge roots for each quantifier and composition. These semantic equivalences are derived, not added as nonuniversal formulas.
3. Numeric successor transition root of §3 for the characteristic of every actual base-L sharply bounded IND formula.
4. Halving transition root U_A from Z689 for every actual open LPV PIND formula A (prior-formed Boolean char with roots as above).

Every member of U is provable in bare PV₁: literal axioms immediate; other roots by finite explicit mathematical proof templates above in that very theory. Base arithmetic source [Jeřábek Lemmas3.1–3.3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=5), bit recursion and ordinary packing helper L612/E613. In reverse, the characteristic roots establish correct sharp formula semantical equivalence by pure logic. Numeric transition roots give every base sharply bounded IND; halving transition root gives every open PIND; literal open axioms and definitions already present. Thus **U and original bare PV₁ have precisely the same first-order consequences in the original actual formation language**. The proof does not require using full theorem enumeration as axioms, all true base arithmetic, or any unproved universal-to-nonuniversal conservation. Use exact syntactic structural alias identification from formation604, not separate arbitrary symbols for same source code. A standard model satisfies U automatically; every model of U satisfies original PV₁ by reverse proof. In particular R670 elementary extension lemma for only literal equations does not ensure the new U roots; Z689 explicitly excluded prior faulty models already with one open PIND root.

For original bad type Valid(c) and ∀p ¬Wshort(c,p), plus actual proved open observer equivalence from R614/D616/Z617, U is now purely universal. Form cofinal finite ground instances of these precise root families and ordinary equality/function congruences, including all ground p terms. Compactness/Herbrand logic gives exact consistency iff all finite ground stages satisfiable: term-model quotient (actual equalities and relation coherence retained) of a consistent full ground type provides a model of universal U and the universal bad type, and any model gives each finite valuation. No extra Skolem truth predicates needed because roots already explicitly universal and fixed term witness selectors are formed. Equivalently finite unsatisfiable stage captures any actual PV proof of target via Herbrand. Thus this is a complete explicit source enumeration in principle. It reduces arbitrary theorem-provenance admission to uniform concrete induction witness templates plus original equations; it does NOT bound the rank/order/size needed to derive correctness of an arbitrary native refuter, prove all these stages SAT, or make the G655 order3 short certificate automatically available on the smaller basis. That G655 certificate assumed a whole arbitrary proved correctness statement admitted as a root. Genuine algebraic proof transport remains a separate requirement. No fixed L₂ result and no novelty claim.


## 6. Independent comparison with completed L692

L692 subsequently appeared and I reviewed its actual formulas. PASS: it gives a smaller presentation than my redundant explicit sharp-root listing. The finite H helper identities are genuine consequences of Def2.1 and actual L612; all T_A roots recover open PIND by pure logic. L692 then uses inclusive scanner via clock S(2t) of length |t|+1 and positive index+1 witness, proving membership/witness facts with that already recovered open PIND. Its successor finder uses one lower register z and upper h=min(x,z+msp(x#1,|y|)); at j<|x| the remaining singleton power halves, candidate either replaces lower, leaves upper x, or replaces upper implicitly, preserving true lower/false upper. At j=|x| remaining singleton value1, so successor is actual. The boundedness and all three cases check. This avoids explicit packed pair helpers in my alternative §3 and requires no ordinary successor induction on the reverse side. Thus even the smaller U of L692 (literal defs, finite H, T_A family) is exactly equivalent to bare PV; additional sharp/ordinary-IND root families in Z697 are optional redundant explicit proof-derived roots useful for ground-stage tracking. No scope inflation or need for all base true sentences.
