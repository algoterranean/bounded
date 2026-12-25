# L692 — Explicit universal presentation including inherited sharply bounded successor IND

Dependencies L596 (actual Jeřábek presentation), L612 (formed elementary helpers), G687/Z689 (open-PIND transition finders). The induction part is now completely covered by an explicit recursive family of actual universal roots, without relying on general universal theorem enumeration or conservation to recover any induction schema. The result is a mathematical presentation theorem for the same numeric bare PV₁. It is not all-stage satisfiability, not an implementation of a machine-checked complete proof checker, and not a fixed L₂ nonproof.

## 1. Actual source and a finite genuine universal helper basis

Use [Jeřábek 2006 Defs.2.1–2.2 pp.2–3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2). The base twelve open matrices plus standard successor induction for sharply bounded base-language formulas form T₂⁰ in this presentation. PV₁ adds all prior-formed Def2.2 literal composition/guarded bounded binary rec equations and PIND for open LPV formulas. Sharply bounded means a quantifier ∃i≤|t| or ∀i≤|t| with i absent from t; ordinary IND, not just logarithmically many successor steps, is inherited. Some details of this choice differ from other notational presentations. We prove equivalence directly to this one.

Retain the twelve literal open arithmetic matrices and all genuine Def2.2 formations. We also retain the following fixed finite collection H of **authentic universal open arithmetic/helper theorem matrices**. This is important: we do not assume the twelve matrices alone bootstrap arithmetic without induction. Each of the extra roots listed below is a genuine theorem of the original theory, as justified by the primary source and L612; adding them in the replacement theory is permitted because the forward inclusion is proved, and the reverse proof explicitly uses them rather than a hidden induction premise.

- Finite nonnegative discretely linearly ordered semiring identities: addition and multiplication commutative/associative, identities 0/1, zero multiplication/distributivity; Sx=x+1; 0≠Sx and S injective; ≤ reflexive, antisymmetric, transitive, total; 0≤x; x<y iff Sx≤y; order preserved by addition (both ≤ and <). Here 1=S0, x<y means x≤y∧x≠y. The corresponding ordinary algebra/order facts follow from [Jeřábek Appendix Lemmas A.3–A.4 pp.14–15 and §3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=14), which prove the base theory contains these IOpen arithmetic facts. Only this finite list of universally closed matrices is retained, not arbitrary IOpen axioms. The usages below are ordinary equality/substitution, discrete order and nonnegative semiring reasoning.
- Actual half/parity and length facts: x=2msp(x,1) or x=S(2msp(x,1)); for legal positive children half(2u)=u and half(S(2u))=u; |positive child|=S|u|; |0|=0, |x|=0⇒x=0; |S(2t)|=S|t|. These follow by Def2.1 msp/length matrices and arithmetic uniqueness of division from Appendix A.4, already used explicitly in L612/E605. For last identity the odd child t may be zero and is always positive, so no exception. The source definition even excludes zero self-edge.
- Actual fixed power singleton facts, where P=x#1: x<P; msp(P,|x|)=1; j<|x|⇒msp(P,j)=2msp(P,Sj). These are universal open consequences of Jeřábek Lemmas 3.1(i),(iii),(viii), 3.3(v),(vi), [pp.4,6](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=4). In detail |P|=|x|+1 implies x<P by length monotonicity; msp(P,|x|+1)=0 and bit |x| set imply msp(P,|x|)=1 by the literal parity formula. For j<|x| bit j not set, so parity disjunction forces even branch. No arbitrary exponent symbol or full unbounded power materialization.
- Actual L612 universal characteristic/selector/predecessor/cap matrices: Not606(z)=1 iff z=0, otherwise 0; Eq606(x,y)=1 iff x=y, otherwise 0; LE606(x,y)=1 iff x≤y, otherwise 0; If606(0,a,b)=b and If606(1,a,b)=a; Cap606(x,y) equals x for x≤y and y otherwise; Pred606(0)=0 and x≠0⇒S(Pred606(x))=x. Their literal formation codes already checked; L612 gives guarded recursion proofs using actual base arithmetic and open PIND. These are fixed finitely many universal equations/implications with exact named functions and no arbitrary truth predicate.

All roots in H are specified logical matrices (abbreviations expanded), not source hashes assumed to confer truth. They may be regarded as a finite paper-authenticated basis of genuine theorem consequences just as existing reviewed helper records. The proofs cited can use original IND/PIND: that is forward theoremhood in the original theory, not an invocation of IND in the reverse proof. No ∀Σ₁ conservation is needed for these elementary helper roots. If a fully machine-authenticated implementation is wanted, these finite sources and their derivations must actually be checked/registered; this report does not pretend to supply those proof files.

For each fixed open LPV formula A, form its Boolean characteristic χ_A by actual prior-term composition of Eq/LE/Not, multiplication for AND, Not of AND-of-Nots for OR, elementary expansion of implication and biconditional. H proves χ_A∈{0,1} and χ_A=1↔A by *metalevel formula-structure recursion*, not object-language induction. Atomic formulas in this language are equality/order on terms. The full prior-only structural formation language already contains these function codes, possibly via existing canonical aliases.

## 2. Replace open PIND by the authenticated universal T_A family

For each open A(a,y), use G687's actual formed finder J_A(a,y), g=0,b=y, at legal child t of u update to t when A(a,u)∧¬A(a,t), otherwise retain previous z. Guards always apply because z≤u≤t, t positive. Original PV proves by one genuine open PIND the universal open theorem

    T_A: A(a,0) ∧ ¬A(a,y)
          → [J_A(a,y)>0 ∧ A(a,msp(J_A(a,y),1)) ∧ ¬A(a,J_A(a,y))].

This is G687/Z689's exact proof; no assumption literal finder equations alone yield T_A. The replacement theory U consists of the twelve matrices, all literal formations, H, and the universally closed T_A for every open A in the fixed recursive LPV vocabulary. Each is provable in original PV, so U⊆Th(PV). Conversely U proves every genuine open PIND by pure first-order logic: assuming A0 and ∀t(A(half(t))→A(t)), a contrary y invokes T_A and its concrete t=J_A, contradiction. Hence we may freely use open PIND in reverse proof below, knowing it is derived entirely from actual universal roots.

The remaining question is the ordinary successor IND for sharply bounded formulas in Def2.1. It is not enough just to write PIND for their open equivalents: need actual successor transition finder in binary time on arbitrary numeric endpoint, plus actual quantifier elimination. Both follow using U's already derived open PIND and finite helper H.

## 3. Actual witness scan eliminates each sharply bounded quantifier

Let χ(a,i) be actual Boolean characteristic of a fixed open predicate. Form a real prior-only notation recursion Rχ(a,y), with g=0, b(a,y)=|y|, common h(a,u,z) = If606(χ(a,|u|), S|u|, z). At every legal child t of u, |t|=S|u| and unconditional bound z≤|u|, so both proposed branches≤|t|. Actual four guarded equations yield desired base/updates; no huge clock.

Two genuine open PIND derivations in U establish:
1. Rχ(a,y)>0 ⇒ χ(a,Pred606(Rχ(a,y)))=1 and Pred606(Rχ(a,y))<|y|. Base vacuous. At legal child if χ(a,|u|)=1 then stored S|u|, predecessor exactly |u| by H, positive and <|child|. Otherwise retain previous z; if positive the induction hypothesis supplies the witness and old index<|u|<|child|. The unconditional bound is genuine. No existential quantifier occurs in this invariant.
2. With free parameter i, [i<|y| ∧ χ(a,i)=1]⇒Rχ(a,y)>0. Base false antecedent. Child t with parent depth j: if i<j+1, discrete order gives i=j or i<j. In first case χ(a,j)=1, so store positive j+1. In second case induction hypothesis makes previous z positive, and either retain it or replace with positive j+1. Thus actual open induction proves every numerical instance, including nonstandard i.

For a sharply bounded ∃i≤|t(a)| with characteristic χ(a,i), take actual clock w=S(2t(a)), whose length is |t(a)|+1 by H, including t=0. The Boolean term Not606(Not606(Rχ(a,w))) is 1 iff scan nonzero. The two open derived universal implications above and ordinary first-order logic give

    Not(Not(Rχ(a,S(2t(a)))))=1  ↔  ∃i≤|t(a)| [χ(a,i)=1].

Forward witness is Pred(Rχ), whose index<|t|+1 precisely i≤|t| by discreteness. Reverse from any bounded witness via implication 2. This equivalence is itself a derived theorem, not an extra nonuniversal axiom. The actual scan code does not have to compute bound t within each step; it scans supplied w only, which is the desired clock. Universal quantifier handled by Not of existential Not.

Proceed by metalevel induction on the finite syntax of a sharply bounded formula B: atoms and Boolean connectives as in §1, each innermost/outward sharply bounded quantifier gets actual formed scan with earlier characteristic, free variables treated as parameters. The bounding term does not contain the bound variable, capture-avoiding substitutions as usual. Thus every fixed sharply bounded B(a,x) has a genuine formed characteristic χ_B and proof in U that it is Boolean and χ_B=1 iff B universally in all its parameters, not merely on standard inputs. No induction on object syntax, unbounded truth coding, or universal quantifier-free elimination theorem is assumed. This also works for sharp formulas with terms in full LPV, though original inherited Def2.1 scheme only requires base vocabulary.

## 4. Actual binary-search successor transition finder for arbitrary numeric endpoint

Even with that characteristic, ordinary successor IND is stronger in appearance than notation PIND: cannot just iterate x successor steps in an FP recurrence when x binary. We give a one-register search with |x| steps for a true→false change. It needs no monotonicity of predicate.

For fixed open A(a,t) and actual χ_A, write P=x#1. Form L_A(a,x,y) by genuine bounded binary notation recursion in y, with base0, bound x, common step on parent u:
- j=|u|, z previous L value;
- if j<|x|, set m=z+msp(P,Sj); if m<x and χ_A(a,m)=1, choose m, else retain z;
- otherwise retain z.

This is one fixed prior-composition body using genuine If/LE/Eq/Not and arithmetic. Bound is unconditional: base0≤x, chosen m<x, retained z≤x from literal rec bound. Thus all actual legal child equations hold with no use of a larger register or clock. For each standard x this takes |x| active steps; no literal unary x required.

Define for any depth j≤|x| actual upper endpoint h=Cap606(x,z+msp(P,j)) (the numerical minimum). The following invariant is one actual open PIND formula in y with free parameters a,x, antecedent j≤|x|∧ A(a,0)∧¬A(a,x):

    z<h≤x,  A(a,z),  ¬A(a,h),   z=L_A(a,x,y).

At base z=0; msp(P,0)=P>x, so h=x. Antecedent implies x≠0, hence 0<x by H. For legal child with depth j+1≤|x|, parent satisfies invariant; let p=msp(P,j+1). Genuine singleton fact gives msp(P,j)=2p. Because h>z, p≠0 (otherwise old h≤z); hence p>0. New candidate m=z+p.
* If m≥x, lower remains z and new h=min(x,z+p)=x, false by premise; z<x.
* If m<x and A(a,m), lower becomes m; new upper min(x,m+p)=old h (semiring), still false, and greater than m because both x and m+p exceed m.
* If m<x and ¬A(a,m), lower stays z and new h=m>z, false.
These are exhaustive by Boolean characteristic and linear order. If child depth>|x| antecedent false, nothing required. Thus U's derived open PIND proves invariant for all notation arguments, without successor induction.

Take actual y=x (length |x|). Then msp(P,|x|)=1. Invariant gives z<x and h=min(x,z+1)=z+1 by discrete order. Define the actual term K_A(a,x)=L_A(a,x,x). We have now proved in U the universal open transition theorem

    S_A: A(a,0) ∧ ¬A(a,x)
           → [K_A(a,x)<x ∧ A(a,K_A(a,x)) ∧ ¬A(a,S(K_A(a,x))) ].

This is an actual ordinary successor transition finder using binary search, unlike previous PIND finder on the half-parent chain. It is also provable in original PV by identical argument because that theory has H and open PIND. May include all S_A as additional explicit genuine universal roots for convenient ground stage presentation; they are redundant over U. No hidden conservation or arbitrary bounded minimization. S_A does not assume a monotone predicate: only endpoints of opposite Boolean truth are maintained.

Given A(a,0), ∀t(A(a,t)→A(a,St)), and a contrary endpoint x, S_A gives actual t=K_A violating the universal step. Classical first-order logic now proves ordinary successor IND for **every open A** in U. Apply this to the open characteristic χ_B(a,t)=1 constructed in §3 and the proved B↔χ_B equivalence at all t. This proves actual inherited sharply bounded successor IND for every B of Def2.1; indeed the same reduction works for fixed sharp formulas in LPV. No fundamental use of original successor IND remains on this reverse side; only the finite H roots and T_A family, whose forward proofs were independently described.

## 5. Exact logical equivalence and effective source enumeration

Let U* be U with optional redundant S_A for all open A. Forward inclusion: all literal/base roots axioms of original PV₁; H authentic finite elementary theorem roots; every T_A and S_A explicit original proof above/G687. Reverse: U proves all genuine open PIND by §2, all genuine inherited sharply bounded IND by §§3–4, all base/literal definitions retained. Thus U, U* and original Def2.2 PV₁ have identical deductive consequences in the full fixed LPV vocabulary. This is a direct proof of a universal presentation of the actual chosen theory, not an appeal to a theorem that an unspecified universal presentation exists.

For a recursive enumeration, dovetail effective finite structural formation codes and all well-formed open formula codes A over those symbols; create canonical χ_A and J_A constituents and actual fresh formation code; emit exact universally closed T_A and optionally S_A using canonical constructed K_A. All were independently proved by the displayed uniform proof schema instantiated *externally* for each fixed formula. No universal internal syntax-evaluator needed; formation prior to use can be ensured by processing each finite dependency tree and skipping structural aliases. Include the finite H list (and its named actual definitions) and the twelve roots. This is an effective universal-root specification not requiring arbitrary theorem proof search. If an executable complete geometric pipeline is needed, implement/verify these open formula/formation transformations, exact standard root templates/digests and ground substitution in the existing provenance checker. Existing Z689 selected finder serialization is proof-template precedent, not yet a general implementation. Full paper theorem equivalence does not authorize unreviewed hashes as formal root proof objects.

With actual original-equivalent Wshort606 and ValidShort reviewed in Cycle618, the exact direct-term no-witness type is unchanged. Dovetail every finite term t(c), all ground substitutions of these roots and that type, with genuine equality/congruence. Unique term-hull model quotient of the full consistent ground diagram satisfies U by universality, hence genuine PV on reverse equivalence. Conversely any genuine PV bad-type model satisfies these roots by forward implication. Thus the PI203 exact all-stage-SAT criterion can use this explicit presentation instead of arbitrary universal proof-closure enumeration, *once the source translation and staging are actually supplied*. This does not show every stage SAT or any cofinal rank bound. Geometry's local order-five finder rule (G687) is useful but must charge authentic roots; no universal bound for arbitrary proof flattening.

This is a first-order numeric result in the actual named vocabulary. Sorted TV⁰/VPV consequences require the separately established actual translation of the target (RSUV/earlier Z32 and L404); no new automatic translation of every bounded theory or formula. Cycle618 Wshort↔original W_run is an actual independently reviewed paper-level derivation using its previously stated conservation, not supplied by the present elementary induction argument; the current presentation equivalence itself uses **no conservation**. We do not identify W implementations merely extensionally, nor claim complete machine verification. Original P≠NP⇒bare PV₁ ⊬ fixed L₂ remains open. This gives the logically sufficient authentic universal source family on which that proof must now work.
