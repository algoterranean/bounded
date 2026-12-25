# L644 — A genuinely universal presentation of first-order PRA in its full PR language

**Result.** The standard classical first-order version of Primitive Recursive Arithmetic with all structurally formed primitive recursive function symbols, defining equations and open induction has an equivalent purely universal axiomatization in the **same language**. This is enough to apply finite Herbrand/KPT to a full ∀∃∀ lower-bound statement whose matrix is the actual PR Boolean comparator/checker, with primitive recursive candidate terms. No Π₂-conservation theorem is being used to transfer that higher-alternation sentence. Subject to the separate audited PR-cost, Ackermann domination and small comparator proofs, this supplies the necessary logical foundation for the new succinct degree nonproof in PRA. Not a claim about standard IΣ₁, PA, or arbitrary quantifier-free calculi.

## 1. Exact theory and primary corroboration

Take PRA in the full first-order language L_PR with 0,S, equality, a symbol for each finite PR construction from initial zero, successor and projections by composition and primitive recursion; separate construction codes can name extensionally equal functions, no requirement of a decision procedure for extensional equality. Include the actual universal defining composition and recursion equations, zero not a successor and successor injective, and the universal closure of the classical open induction scheme

    (A(0,p) AND ∀n(A(n,p)→A(Sn,p))) → ∀n A(n,p)

for every quantifier-free formula A in that full language with free parameter tuple p. Derived arithmetic, Boolean and coding operations refer to actual finite PR constructions, not unverified totality of all recursive functions. This is the ordinary first-order PRA, distinct from the quantifier-free rule-of-induction presentation when the target sentence has unbounded quantifiers.

Primary direct confirmation: Jeremy Avigad, [Proof Theory and Proof Mining II: Formal Theories of Analysis, p.8](https://www.andrew.cmu.edu/user/avigad/Talks/helsinki/helsinki2.pdf#page=8), explicitly explains universal axiomatization of first-order classical PRA using bounded quantification inside induction, then Herbrand. His [ASL lecture, p.13](https://www.andrew.cmu.edu/user/avigad/Talks/asl04.pdf#page=13) specifies the defining equations/open induction and distinguishes first-order from quantifier-free presentation; p.15 separately states the IΣ₁ Π₂-conservativity result. The following direct derivation gives an explicit transition witness instead of importing the bounded-quantifier elimination as a black box. No assertion of Π₃ conservation from IΣ₁ (which is not needed here).

## 2. Actual quantifier-free characteristic functions in PRA

For completeness need characteristic terms for the *actual open formulas*, not merely the external fact their standard predicates are computable. Use genuine PR definitions:

    pred(0)=0, pred(Sx)=x;
    Z(0)=1, Z(Sx)=0;
    I(0,a,b)=b, I(Sx,a,b)=a.

1=S0. Open induction proves `x=0 OR x=S(pred(x))` (base immediate, step follows from pred equation); source zero/nonzero successor axioms then give Z(x) Boolean and Z(x)=1 iff x=0, as well as I(c,a,b) selecting a for c=1 and b for c=0. These are actual derivations including the nonzero case, not extrapolated from concrete numerals.

One can avoid reliance on a pre-existing order/equality decision lemma by constructing equality indicator as follows. Numerical downcounter u(x,n) and overshoot counter v(x,n) defined by primitive recursion in n with x parameter:

    u(x,0)=x,                 u(x,Sn)=pred(u(x,n));
    v(x,0)=0,                 v(x,Sn)=I(Z(u(x,n)), S(v(x,n)), v(x,n)).

The actual ordinary addition PR equations imply successor-left addition, commutativity, and cancellation by routine **open** inductions (successor-left by induction on second addend, commutativity thereafter by induction on second addend, right cancellation by induction on common second addend using injectivity; left cancellation follows by commutativity). Use them in the explicit quantifier-free invariant for fixed x, varying n:

    u(x,n)+n = x+v(x,n),     u(x,n)=0 OR v(x,n)=0.       (Q)

Base n=0 obvious. If u=0, next u=0 and next v=Sv, so equality advances on both sides by S, and first zero conjunct holds. If u≠0 write u=S(pred(u)), using the actual predecessor theorem; next u'=pred(u), v'=v. Then u'+Sn=u+n=x+v, and old disjunction gives v=0, preserving the second conjunct. This is legitimate open induction in the full PR vocabulary. For Eq(x,n):=I(Z(u(x,n)),Z(v(x,n)),0), the function is Boolean and equals1 iff both u,v zero. By (Q) this implies n=x. Conversely if n=x, (Q) and cancellation (using commutativity) give u=v; one is zero so both zero. Thus Eq=1 iff actual mathematical equality in every PRA model, with explicit proof using only open induction. No bounded least-number principle or extra atomic decidability axiom assumed.

For any quantifier-free A(n,p), construct a finite PR characteristic χ_A by composing Eq on the two terms of each atomic equality, Z for negation of a Boolean, and I to form conjunction/disjunction (other classical connectives reduce to these). If a PR relation is named, use its characteristic equality in the definitional presentation; no arbitrary relation symbol with only external interpretation. Structural analysis on the finite formula A, with the just-established actual Boolean equations, gives the PRA-proved open universal facts χ_A∈{0,1} and χ_A=1 iff A. This structural analysis is in the metatheory on the fixed formula, not a new internal truth predicate for arbitrary formulas or an axiom recognizing all true PR equations.

## 3. Exact bounded transition finder and replacement of induction

For each A(n,p) use its actual PR characteristic to define the finite construction f_A(n,p) by primitive recursion in n:

    f_A(0,p)=0,
    b_A(n,p)=I(χ_A(n,p), Z(χ_A(Sn,p)), 0),
    f_A(Sn,p)=I(b_A(n,p), n, f_A(n,p)).

Externally f_A scans adjacent indices j<n and saves the latest one with A(j,p) and ¬A(Sj,p), or dummy zero. It is a bounded PR search by construction; no minimization over an unbounded predicate. We need not require it return the least transition or even prove the numeric bound internally for the logical replacement. Its defining equations are genuine universal defining equations in the full L_PR (all constituent functions are finite formed constructions). Its guard correctness follows from §2: b_A Boolean and b_A=1 iff A(n,p)∧¬A(Sn,p).

Apply **open induction on n** in ordinary PRA to the exact quantifier-free invariant

    A(0,p) ∧ ¬A(n,p)  →
        A(f_A(n,p),p) ∧ ¬A(S(f_A(n,p)),p).            (T_A)

Base n=0: antecedent contradictory. For step assume invariant at n, and assume A(0,p)∧¬A(Sn,p). If A(n,p), then b_A=1 so f_A(Sn,p)=n and actual transition A(n),¬A(Sn) is precisely the claimed conclusion. If ¬A(n,p), induction hypothesis gives genuine transition at f_A(n,p); b_A=0 and f_A(Sn,p)=f_A(n,p), so the same transition proves conclusion. No other case. Classical excluded middle for A(n,p) legitimates this split. Thus actual first-order PRA proves the universal closure of T_A using only its original induction scheme, not an arbitrary existential Skolem function.

Let U_PR consist of the same universal source arithmetic/PR defining axioms as PRA and, in place of the ordinary induction schemes, the universal closures of T_A for every quantifier-free A in L_PR. Note even A mentioning some other transition functions poses no dependency issue: all functions are already present by their finite PR construction; building χ_A and f_A from the fixed finite terms adds finite structural dependency, not an arbitrary self-referential name. Each T_A is a genuine first-order universal sentence because its matrix is quantifier-free. Its derivability follows above, so every U_PR axiom is a PRA theorem.

Conversely U_PR proves each PRA induction instance by pure classical logic: assume A(0,p) and ∀n(A(n,p)→A(Sn,p)). Fix arbitrary c. If ¬A(c,p), instantiate T_A at c,p. Its conclusion says A(f_A(c,p),p) but ¬A(S(f_A(c,p)),p), contradicting the assumed step instantiated exactly at f_A(c,p). Hence A(c,p); universal generalization gives ∀c A(c,p) and discharge assumptions. No induction used in this reverse derivation. Thus **U_PR and first-order PRA are deductively equivalent throughout the full first-order language L_PR**, not merely conservative in the Π₂ fragment. If L_PR is initially presented with fewer definitional aliases, expand by the same finite PR constructions and their ordinary defining identities, or choose the full structural-code presentation at outset. No new non-PR Skolem functions or truth schema needed. All U_PR axioms are standard sound because they are actual PRA consequences (also easy to see external finite transition search). This is the stronger universalization needed for arbitrary finite Herbrand proof extraction.

## 4. Application to the exact succinct-indexed native sentence

In this full actual L_PR, the intended Ackermann-degree comparator (R646) is a **fixed ordinary FP supplied-data algorithm** on encoded numbers/words; hence PR as a numeric function on binary representations, e.g. simulate that fixed time-bounded machine for its explicit polynomial-in-bitlength cutoff using ordinary PR bounded simulation. Its named symbol is obtained by that actual finite construction (or by the explicit capped recurrences). Same for exact supplied native trace, Good and EarlyAccept checkers from the original unchanged syntax. No actual PR function symbol for full binary Ackermann growth is admitted. The comparison's expected standard interpretation is the external finite Ackermann degree vs supplied elapsed tally; the internal matrix simply evaluates the fixed PR boolean methods. Since the outer quantifiers are unrestricted first-order variables, the complete sentence may have prefix ∀E,D∃Y∀U,Z and an **open** matrix in L_PR, with exact original marks/elapsed lengths. If desired pack input/reply tuples via fixed genuine PR projections. Only standard evaluation of these actual functions is required in the Herbrand contradiction. No assumption that PRA proves a nonprimitive-recursive total clock witness.

Suppose first-order PRA proves that exact lower-bound sentence. By full equivalence it is a U_PR theorem; ordinary Herbrand/KPT finite witnessing in universal theory now supplies a fixed finite list of L_PR terms in the input and prior reply arguments, whose disjunction is standard-true (T sound). This is ordinary first-order Herbrand on a universal theory, not a Π₂ witnessing principle applied improperly to a ∀∃∀ sentence. For the F-only decision extra ∃ after reply, the same universal theory permits actual general Herbrand/Skolem counterfunction argument used in D640, provided the code has the genuine marked raw-word domain and open Boolean checks; D648 handles that proof. All non-query symbols are actual PR functions, not arbitrary recursive algorithms. For each fixed term, its standard numerical function is PR; E645/G647 separately audit the necessary **actual deterministic runtime bound** on evaluation in input bitlength, including previous-stage native simulation/reply and numeral-size growth. Finite nesting of such PR costs is PR, so the expected diagonal strategy chooses a degree eventually dominating this total cost (Ackermann diagonal). The fixed polynomial actual specializer and genuine early replies remain unchanged. This is conditional on the separate proof of Ackermann eventual domination and honest comparator semantics, not inferred from the universalization alone.

Therefore the key logical obstacle for applying finite diagonalization in first-order PRA is removed: the exact theory has the needed universal PR presentation. This does not extend automatically to IΣ₁, much less PA/ZFC. IΣ₁'s known Π₂ conservativity over PRA (primary Avigad p.15 cited above) is a different theorem and gives no transfer of an arbitrary ∀∃∀ or ∀∃∀∃ statement. A full proof of universalization into a language with appropriately bounded computable symbols would be needed separately. No ordinary unary or tower-degree formulation's nonproof in PRA follows from merely having PR KPT witnesses (their runtime may exceed every elementary fixed-height bound, hence the Ackermann-indexed new formulation). Original fixed L₂ still open; no novelty claim.
