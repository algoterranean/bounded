# Z2595 — Cofinal payment obstruction, non-closed payable core, and anchored guard nonconservativity

Original Oliveira 5.15 remains unresolved. This cycle isolates a genuine obstruction to paying the actual quasipolynomial Q short-proof query in Z2587. It uses the literal original EF proof and Cook bounded-proof query, actual formed binary PV length/smash, not a substitute complexity statement. Main advance: cofinal repair cannot create the missing resource; even restricting to the payable core of a constructed actual Tail model does not in general give an LPV model.

## 1. Literal payment and cofinal invariance

Let Q(n)=n#n=2^{|n|²}, **n is numerical formula length**, not the formula code itself. Define Pay(b): ∃w |w|≥b and PayQ(n): Pay(Q(n)). A long word is sufficient to build the exact unary marker by feasible truncation/bit-filling; it is not necessary to assume this marker is already all ones. The actual archived formed language uses `len` and `smash`; the actual literal one-free-variable FOL formula for PayQ is

    ∃w (n#n ≤ |w|).

QPayment2595.lean constructs this exact formula, checks semantic equality in arbitrary structures, standard interpretation Q(n)=2^(n.size²), and standard payment by literal word code 2^b with length b+1. This is not an FP total marker function in nonstandard PV.

**Theorem.** Let H⊆N be cofinal LPV embeddings with actual length monotonicity in N. For any old b∈H, Pay_H(b) iff Pay_N(b); likewise for PayQ_H(n) at any old n∈H. Only monotonicity of length and transitivity of numeric order are required, no induction or initiality. Proof: if N has a w with |w|≥b then choose h∈H with w≤h in N by cofinality. Then |h|≥b and term/order reflection brings payment back to H. The other direction is immediate. In particular the property remains invariant under arbitrarily many cofinal S₂/PV/T_a repair stages or cofinal unions. The actual universal-open length monotonicity formula is true in the standard model and is inherited by a true-universal extension or by the cofinal models embedded into ordered arithmetic in our prior construction. This verification does not automatically prove the law from every weak intrinsic binary axiom presentation; it is an explicit required standard arithmetic property.

Stronger: in any higher ∃strict Π1b-closed T_a model H, PayQ at old n is invariant in **all T_a extensions** of H, even noncofinal. It is ∃open, a special case of the closure reflection (vacuous bounded universal). The same holds if taking higher closure for T_a+U_FP instead, with extensions of that theory. This applies to old parameters, not to a new n arising in a noncofinal extension. A higher-closed model cannot be repaired by adding merely a missing unary Q-domain in a later T_a extension.

## 2. Unpaid Q at a mixed boundary cannot be locally repaired by paying it

Use exact Z2587 setting: H EF-complete PV with actual Tail(a), higher-closed for T_a; ambient N cofinal S₂ over H, actual padded negative formula ψ≥a at an ambient mixed adjacent boundary (with old positive predecessor witness). Let n=|ψ| belong to N. If PayQ_N(n) fails, **no cofinal extension of N can make it paid**, even if n is new outside H. In every such extension every actual proof code p has length <Q(n), by failure of payment. Thus a proof of ψ of any length in any such extension automatically meets the literal Tail cap.

Consequently the exact two-case repair criterion is:

- When PayQ_N(n) holds, the Z2587 single paid query for actual ordinary EF proof p with |p|≤Q(n) controls retention of ψ's negative sign. An EF refutation of this query forces the sign to flip in every cofinal T_a completion.
- When PayQ_N(n) fails, any cofinal T_a extension retaining ψ's internal tautology must have some actual ordinary EF proof of it, and any such proof is automatically short. Such persistent proof exists iff there is **some old code cap c∈N** such that N does not EF-refute the literal bounded-existence query “∃p≤c EFProof(ψ,p).” For the reverse direction use ROOT2495 single-step on that exact Cook query to add an actual bounded proof, then Z2563 cofinal Tail completion density preserves it. For the forward direction cofinality bounds the actual proof by old c and soundness forbids an old refutation of the query. If all these cap queries already have refutations, no negative retention is possible. At a failed higher-closed mixed boundary the latter obstruction holds, since a retained proof plus the previous positive witness projects to a forbidden actual certified pair.

This second branch was implicit in Z2531/Z2571 all-cap obstruction; the new payment-invariance theorem rules out trying to make it a single Q-cap query by extending the model cofinally. Passing to a union or changing the cofinal recut does not fix missing payment. These conclusions do not create a q-free boundary or prove that any actual EF refutation is absent.

## 3. Fixed-anchor guarded universal-open conservativity can actually fail in the unpaid branch

Assume H higher-closed for T_a (or for T_a+U_FP) and old n has no PayQ witness. All extensions in that theory omit PayQ(n) by higher closure, without cofinality. By ordinary compactness of the literal first-order theory plus complete atomic diagram of H, finitely many atomic/negated-atomic diagram facts δ(u,a) suffice:

    T_a ⊢ ∀u,w [δ(u,a) → ¬(Q(n(u,a))≤|w|)].

Use T_a+U_FP instead if that was the chosen closure theory. n may itself be one of the components of u. The named parameter a remains the fixed anchor constant. This is universal-open after variables close; all other old names are replaced with u. It is not a rule-layer theorem about arbitrary a, nor a bounded existential claim.

If the particular H also satisfies the true universal-open theory, δ has a standard realization for some (u,a): otherwise universal closure of ¬δ in the original language would be standard true, contradicting its evaluation in H after anchor treated as a variable. Standard arithmetic pays every standard Q, as demonstrated by the literal witness above. Therefore the displayed anchored guard theorem is FALSE in standard arithmetic when a is allowed that standard interpretation. It cannot be derived in a standard-sound unanchored base (PV₁/S₂¹, with an arbitrary unused anchor constant), even with the true universal-open axioms. In this situation blanket universal-open conservativity of T_a over that base **is actually impossible**, not merely unproved. The chosen closure theory's consistency plus this standard-realizability premise are essential; no new H satisfying both premises is asserted. This says nothing against Z2563 moving-anchor T_orig conservativity, since T_orig permits changing a and cannot universally quantify it in the conclusion.

## 4. Concrete counterexample: payable numerical core need not be a PV cut

The set P_Q={n : PayQ(n)} is an initial numerical subset whenever true monotonicity of Q holds. With true universal-open FP arithmetic it is closed under addition and multiplication: for n,m≤r=max(n,m), r≥1, if w pays Q(r), then |n+m|≤2|r|+1≤3|r| and |nm|≤2|r|, so Q(n+m),Q(nm)≤Q(r)^9. Four applications of the actual smash s↦s#s to w produce length≥|w|^16 and pay both. This statement is one universal-open standard inequality for the explicit formed term, hence available in U_FP structures; case r=0 separately Q(0)=1. It does not establish arbitrary polynomial-time function closure because output LENGTH may grow as a polynomial, not output numerical value.

**Actual nonstandard obstruction.** In a recursively saturated nonstandard PA ambient M take nonstandard t and m=2^{t²}; choose a seed e with |e|=m. Let I be its standard polynomial-in-m initial length cut: x∈I iff |x|≤m^k for some fixed exterior k. As usual this is actual LPV-closed, inherits bounded induction S₂/T₂, and is restricted-saturated in the sense used by Z2515. Define old numeric n=2^{t−1}. Then |n|=t and n#n=Q(n)=m. Both n,m belong to I. For payment of n, the ambient word 2^m has length m+1 and thus belongs to I. Hence PayQ_I(n).

But Q(m)=2^{(t²+1)²}>2^{kt²}=m^k for each exterior standard k because t is nonstandard. No word in I pays Q(m), and PayQ_I(n#n) fails. Therefore P_Q is NOT smash-closed. The exact standard arithmetic identities/inequalities are checked in Lean, then transferred into the PA ambient as ordinary arithmetic calculations. For this model we need no unproven EF hardness or windows.

Further, Z2515 yields an EF-complete actual Tail(a) PV hull H cofinal over I (with anchor length |e|=m and a compatible empty condition). Positive and negative payment facts for n and m survive by §1. Thus even in this *actual signed-tail* model, taking the Q-payable numerical core is not in general a model of LPV, and it loses the original tail anchor length m itself. This particular H need not fully higher-closed or S₂. A cofinal relative higher closure as Z2563 would preserve the counterexample; unrestricted noncofinal higher closure could alter payment. This proves a real obstruction to the proposed local core recut, not that all T_a models lack a Q-closed subdomain. The narrower Q-closed initial-cut weak-consistency route from Z2587 still requires its own unresolved long EF windows.

## 5. Verification and scope

QPayment2595.lean imports exact historical BinaryPVFOL and BinaryPVBaseAxioms and checks literal pay-cap/pay-Q formula semantics, actual embedding functor transfer, cofinal reflection, true standard monotonicity matrix, standard payment and guard failure, higher-closure payment interface, and the concrete Q-numerical counterexample identities. The higher closure, compactness, cofinal model constructions and actual EF query transport are external mathematical arguments using Z2515, Z2563, Z2579 and exact literal checker interfaces (R2569/D2570 onward). No claimed full Lean proof of first-order compactness, arbitrary object-PV EF soundness or new physical EF compiler. No new 5.15 independence or PA independence statement. Nothing pushed.

Final Lean verification: 16 principal explicit audits, 2 axiom-free, ordinary propext/Classical.choice/Quot.sound only; no errors, warnings or sorryAx. Replay uses pinned 4.26.0 and recovered exact historical cache, not a full archive rebuild.
