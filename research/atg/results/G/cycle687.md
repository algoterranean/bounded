# G687 — Authenticated binary-induction transition finder and literal fixed-order rule transport

This is a proof-theoretic refinement of G679/G671, for actual open PIND in the formed PV language and L676's genuine parser-tail invariant. It gives a controlled universal replacement of the **open PIND scheme** relative to the other actual axioms, and a constant-order literal certificate of an induction conclusion once its authentic finder/step/base theorem roots are supplied. It does NOT remove induction from the genuine theory, settle inherited sharply bounded induction universalization, or establish cofinal rank separation under P≠NP.

## 1. Actual bounded notation-recursion finder

Let A(a,y) be a fixed quantifier-free formula in the actual PV vocabulary, with parameters a. Use its actual Boolean characteristic χ_A(a,y) with a proof χ_A∈{0,1}, χ_A=1 iff A. For the numeric language this is finite structural composition of the genuine equality/order tests and Boolean Not/If/conjunction/disjunction of L612/E605; a named predicate requires its authentic defining Boolean term, not an opaque truth oracle. The construction is for each fixed written formula, not a new general internal formula-truth function.

Form a fresh *actual prior-formed* function J_A(a,y) by Def2.2 guarded bounded recursion on binary notation. Base g(a)=0; bound b(a,y)=y. For a parent u and actual legal child t=2u (u≠0) or 2u+1, with previous value z, use the respective actual prior-formed step term

    H(a,u,z)=If606(χ_A(a,u) · Not606(χ_A(a,t)), t, z).

There are two literal step terms, with the appropriate 2u / 2u+1 child expression; this displays their common form. All constituents are actual finite term compositions involving already formed functions. The selector is Boolean by the characteristic proof and L612's actual If/Not truth equations. On the base, 0≤0. At the recursive step, the unconditional value bound gives z=J_A(a,u)≤u≤t; either actual branch yields a value≤t. Thus the corresponding genuine guarded base/edge equations discharge with genuine arithmetic, with no assumption of global unguarded recursion or full exponential clock. The result is latest encountered true-to-false child on the prefix chain, or dummy0, by its ordinary standard interpretation. This report specifies the genuine formation/proof mathematically; no new machine-serialized function/proof artifact is claimed.

## 2. One actual PIND proves the universal finder theorem; converse in pure logic

Use the actual open formula in y

    A(a,0) ∧ ¬A(a,y) →
       [z>0 ∧ A(a,msp(z,1)) ∧ ¬A(a,z)],     z=J_A(a,y).             (T_A)

Here z is a term abbreviation, not an extra quantifier. Apply actual open PIND to this formula. At y=0 the antecedent is false. For an actual positive child t with parent u=msp(t,1), assume the invariant at u, and assume the antecedent at t. If A(a,u) holds, the step selector chooses J_A(a,t)=t, so the conclusion is exactly the known transition (u true,t false), with t>0. Otherwise the induction hypothesis supplies the transition at J_A(a,u); the step selector is zero and the child preserves this same witness. The base and legitimate child cases are exhaustive by the actual arithmetic half/parity theorems. Therefore the universal closure of (T_A) is an authentic bare PV theorem using open PIND. It is not a consequence of the finder definitions alone.

Conversely, retain actual definitional equations and (T_A) as a universal open axiom. Given A(a,0) and ∀t(A(a,msp(t,1))→A(a,t)), suppose ¬A(a,y). Instantiate (T_A) at this y, obtaining the actual concrete term z with A at its parent and ¬A at z. Instantiate the universal step at z, contradiction. Generalize y and discharge. No further induction or numerical search is needed in this reverse derivation.

Thus replacing every open PIND scheme instance by the corresponding genuine universal (T_A), with the actual structural function definitions, is deductively equivalent **relative to the other actual axioms**: old PIND proves each finder theorem, and the finder theorems prove the original PIND schemata. This is the binary-notation/FP analogue of L644's ordinary PR recursion finder, with the explicit bound y in the actual Def2.2 clauses. It does not claim all of Jeřábek Def2.1/2.2 is now supplied by literal definitions and these schemas alone: inherited sharply bounded induction and any other genuine source axioms still need their own universalization/proof-closure treatment (L596). No new arbitrary Skolem function or standard truth oracle is introduced.

The resultant proof-sensitive **structure of induction provenance** is useful: for each fixed A the authentic induction content can be isolated in one uniform finder theorem of bounded outer Boolean structure, then any induction application can be grounded at the actual single term z=J_A(a,y). A ground implication from that theorem is not established by merely defining J_A.

## 3. Constant-order literal transport of an induction conclusion

Assume an actual proof application supplies the base A(a,0) and the genuine universal step. For a chosen ground y and z=J_A(a,y), use four actual E597 truth atoms/gates

    a₀=A(a,0), b=A(a,y), u=A(a,msp(z,1)), v=A(a,z).

The genuinely proved finder theorem has the universal clause-shaped projections

    ¬a₀ ∨ b ∨ u,
    ¬a₀ ∨ b ∨ ¬v.

The actual step instantiated at z is ¬u∨v. We use these projections as genuine proof-bearing roots or as explicitly derived consequences from the retained actual finder/step roots. We do not insert them merely because ordinary standard evaluation makes them true. The base is [a₀]. The positive-z conjunct of (T_A) can also be retained; the stated open step includes the equality case t=0, so no extra positivity guard is needed for this local inference (with a positive-only variant retain and charge it).

In the direct clause presentation their falsity indicators are

    b₀=1+a₀,
    f₁=a₀(1+b)(1+u),
    f₂=a₀(1+b)v,
    f_s=u(1+v).

Exact squarefree F2 identity:

    1+b = (1+b)b₀ + f₁ + u f₂ + a₀(1+b) f_s.                     (1)

Expand the linear-factor multipliers. Each is an actual column of union order≤4. No length of y, number of notation ancestors, or complexity internal to A's truth gate occurs in (1). Arbitrary formula truth atoms are actual E597 root gates with their own retained definitions, not new free truth symbols.

For the actual E597 **asserted theorem-root with OR/NOT gate encoding**, the literal clause falsity certificates used above have bounded order too. For a k-literal authenticated OR root, k≤3, with root gate p and child literal gates ℓ_j, the definition [-p,ℓ_1,...,ℓ_k] and root [p] give the literal OR falsity ∏(1+ℓ_j) by adding the actual p times that product to its (1+p) multiple. Union order≤k+1. A negation gate n=¬x has definition falsities nx and (1+n)(1+x), whose sum is 1+n+x. Thus replacing a factor 1+n by x in the OR falsity costs another actual multiple of that negation relation of union≤k+1; if several negated literals occur replace one at a time. The root/definition derivation and each replacement use only the actual literal clause IDs. Consequently f₁ and f₂ have actual flattened certificate order≤4, f_s order≤3, b₀ order1. Substitution into (1) yields a literal order≤5 certificate for 1+b in the expanded actual package without asserting the high-level induction-conclusion root [b] itself. This bound is for the specified projected OR-root encoding, not an automatic order bound for proving arbitrary universal step premises or finder projections from their expanded arithmetic proofs. Those can be authenticated actual open theorem roots, or their own literal provenance must be transported with the corresponding G663/G671 costs.

Hence one rank dual at order five on such an actual ground package must give λ(b)=1, regardless of how large the ground y term is interpreted. In G671 terms the authenticated induction-conclusion addition can be eliminated **relative to the actual transition-finder/base/step roots** with this explicit union-order certificate, instead of expanding a potentially nonstandard number of recursion edges. This is a concrete proof-rule-level transport; it is not elimination relative to literal Def2.2 source equations alone.

## 4. Actual application: L676 parser-tail invariant and R670's obstruction

Take exactly L676's genuine open invariant

    A(a,q,y) := (3q+2≥n) → [ CnfRec606(a,y)=CnfRec606(a,A_prefix(y,q)) ],

where a=(e,p,raw,n,ans,al) and the actual prefix term is

    A_prefix(y,q)=msp(y,SubRec606(|y|,q,y)).

L612's actual subtraction/prefix identities and the actual CnfRec common frozen step establish base and uniform notation step for this invariant as in L676. Its characteristic is a genuine finite composition of Eq606, Lt606/Not606, If/Boolean operations on the actual CnfRec and prefix terms; require the already reviewed helper equivalences, not a fresh opaque relation. Thus the formed transition finder construction of §1 applies to this real open formula. Given its authentic finder projection theorem roots, base and step instances at J, the literal order-five proof in §3 forces the tail-invariant truth gate for any supplied y. This is a source-proof compression in the number of *actual recursion edges mentioned*: one selected parent/child pair, not all ancestors. The finder term itself may inspect the prefix chain through bounded recursion; the symbolic proof does not assert it is a constant-time native computation.

For q=0,n=0, the actual prefix is 0 and this is R670's zero-parser-freeze induction obstruction (use the authentic base initialization equality if replacing R(0) by Init). In R670's actual defining-only M*, fixing e=p=y=c gives base A true but A(y) false, while the actual local step preserves truth globally. Therefore there is **no domain element z** at which A(parent(z)) is true and A(z) false. Adding any total interpretation of the genuine finder defining equations permitted by the defining-only extension lemma cannot make (T_A) true on this tuple, regardless of which witness value it chooses. The authenticated finder theorem genuinely fails there. This gives an exact proof-relative obstruction: it cannot have any-order literal ideal provenance from the complete defining-only stage constraints satisfied by that valuation, just as G679 showed for (P). A change to auxiliary gate representations cannot repair this missing induction information while preserving the old genuine relation values.

More generally finite-state/regular local transitions alone do not warrant induction. Even an invariant with two truth states whose actual local frozen step is the identity has externally disconnected nonstandard components in R670; locally valid transitions and the genuine base do not force the distant truth state. A regularity theorem proven in the actual source may help authenticate base/step or simplify finder predicates, but without a genuine induction/finder root cannot supply the global universal assertion. The literal order-five transfer is conditional on actual finder provenance and actual local step, not a claim that finite-state geometry alone implies PIND.

## 5. Implication for the endpoint

Open PIND provenance can be organized as uniform authentic transition-finder schemas plus actual local step/base proofs, with a fixed-order literal inference from them. This provides a principled alternative to unrolling arbitrary nonstandard notation paths or admitting an untracked induction conclusion. However both the genuine finder theorems and genuine step proofs must enter the actual cofinal source presentation; the proof complexity has not disappeared. The explicit defining-only countermodel proves a hard obstacle to deriving these roots merely from actual formation equations. No satisfaction theorem for arbitrary finite collections of such authentic finder schemas, no uniform source-proof rank bound, no inherited sharply bounded induction elimination and no G591 cofinal separation from P≠NP are supplied. Original fixed L₂ nonproof remains open. No synthetic geometry or numerical control is introduced.
