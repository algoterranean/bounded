# A2518 — Mixed-order modular witness extraction and EF zero certificates

**Status:** exact Boolean-domain chain-ring extension of the constructive witness selection route, with explicit uniform polynomial time for a fixed exterior number of orders. New sufficient structural condition for BRCP, not proof that ordinary FP sources satisfy it. Four kernel component checks and actual historical Val controls. No push.

## 1. Why fixed-order mixing is worth revisiting

A2494 extracted actual satisfying witness words by online prefix-state span, but required a common variable order for all evaluated algebraic maps whose outputs are added. A2502 proved that changing order can introduce exponential cut width: for across-side alternating runs, an order of width r with c switches can have factor width r^c. We now avoid that conversion entirely for **a fixed number of distinct orders**. Each ordered map can retain its original variable order, including arbitrary alternation, each entry at the original p-adic precision.

The field result of Gurjar, Korwar, Saxena and Thierauf, [*Deterministic Identity Testing for Sum of Read-Once Oblivious Arithmetic Branching Programs*, CCC 2015](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2015.323), Theorems 3.1–3.2 ([author PDF](https://www.cse.iitb.ac.in/~rgurjar/papers/sumROABP.pdf)), gives a polynomial white-box PIT for a constant number of ROABPs in different orders using partial derivative/evaluation dimension relations. Its complexity has double-exponential dependence on the number of summands. Field reduction of a prime-power-valued actual support mask is unsafe (all positive values can be p-divisible, as A2494's real witness examples show). The following direct adaptation works over the full finite chain ring, operates on Boolean restrictions/actual assignments, and supplies constructive witness extraction. No novelty claim for the field algorithm; novelty of this ring specialization relative to prior literature is not established.

## 2. Exact zero test over the original prime-power ring

Let R=Z/p^s and have explicit ordered linear state expressions

```
 f_j(w) = u_j T_{j,n-1,w[π_j(n-1)]} ... T_{j,0,w[π_j(0)]} v_j
 F(w) = f_1(w)+...+f_c(w)
```

in which every term may have its own full fixed literal permutation π_j of the n Boolean witness variables. State widths≤r, constants explicit, arbitrary zero divisors and cancellations allowed. It suffices to permit a term to ignore variables by using equal transitions for either bit. This representation is equivalently an ROABP whose current edge matrix is affine `(1−x)T_0+xT_1` on the Boolean domain, but no field interpolation or polynomial coefficient division is used here.

**Theorem:** For each fixed exterior c there is a deterministic polynomial-time white-box test of whether F(w)=0 for every w∈{0,1}^n at the original modulus p^s, and a deterministic polynomial-time algorithm returning an actual Boolean w with F(w)≠0 if one exists.

### Induction over the number of orders/terms

Choose A=f_1 and B=f_2+...+f_c. Follow A's literal order only, using A2494's genuine prefix representative construction. Start with K_0={empty}, including it even if its state is zero. At depth j, for every kept prefix a∈K_j and next bit b, compute the actual child state of A. Select from these children a set K_{j+1} of actual words whose states generate the child span. Over the finite chain ring, the irredundant module basis has at most r actual representative words. By the explicit minimal-valuation pivot algorithm (A2494, A2510), obtain **coefficients** γ_{j,a,b,q} such that

```
   state_A(a·b) = Σ_{q∈K_{j+1}} γ_{j,a,b,q} state_A(q).   (1)
```

A's suffix maps being linear, (1) implies for every suffix t (still in A's literal order)

```
   A(a·b,t) = Σ_q γ_q A(q,t).                             (2)
```

Interpret a·b and q as actual assignments to the SAME set of first j+1 variables of π_1. All other variables t remain free. Now recursively test whether each of the at most 2nr actual function relations

```
   B(a·b,t) − Σ_q γ_q B(q,t) = 0    for every t             (3)
```

holds. For each original other term f_i, restriction of a common set of variables to various fixed bit values leaves a program in its own original order: replace the corresponding matrices by the selected constant transition, or remove and absorb them. Its ≤r+1 copies in (3) all retain that order, so combine them into a block-diagonal direct sum with weighted final row. This gives one term of width at most r(r+1) for each i=2,...,c, hence a recursive zero test with **c−1 terms**, not an unbounded number of different-order copies. If c=1 there are no B relations to test; the previous single-order module algorithm suffices.

If a recursive check fails, return nonzero: if the original F had been identically zero then B=-A and all its relations (3) would hold. Finally for every kept full assignment q∈K_n test the actual scalar A(q)+B(q)=0. If any fails, return nonzero. Otherwise F is identically zero: F itself satisfies (2)+(3), hence each actual kept prefix child function equals the indicated combination of next kept prefix functions. Backward induction over arbitrary suffix lengths from the final zeros proves F(empty,w)=0 for all Boolean w. The Lean theorem dependency_zero checks this exact backward implication for explicit modular linear combinations. The original code uses ordinary row/column arithmetic, not reduction to field rank or arbitrary PIT.

For n=0 evaluate the constant expressions. If the initial state or all later states vanish, the prefix list may become empty; (3) for the last nonempty children explicitly checks the corresponding B functions zero. The induction covers this case too. Requiring identical surviving variable sets across copies is essential; it holds because every relation fixes precisely the same positions of π_1, regardless of values.

### Complexity, exact witness, and independent raw check

The recurrence is T(c,n,r,s)≤O(nr)T(c−1,n,r(r+1),s)+poly(n,r,s,log p), since all pivot/membership arithmetic uses at most r coordinate stages, unit inverses via Euclid, and explicit columns. Thus for fixed exterior c, polynomial in explicit input sizes (exponent roughly grows like 2^c), not uniform polynomial for a growing number of terms. This is compatible with the analogous GKST field cost dependence, but directly on Boolean functions over R. If one first groups terms by identical order, dimensions add within each class; only the number of distinct orders matters for the fixed-c recursion.

To extract w when the test says nonzero, choose any fixed literal variable order, fix each next bit to zero, test restricted expression. If still nonzero keep zero; otherwise choose one. Existence persists because both Boolean branches are exhaustive. After n steps the actual w has F(w)≠0. Test final actual raw Val independently before placing any witness into a positive pack. The construction never converts a nonzero univariate field evaluation into a Boolean witness or assumes that field reduction retains the signal.

## 3. Extension to the A2494 BRCP condition

For each fixed legal unary FP roster G and infinite P neighborhood S, suppose on an infinite P refinement S' the actual raw relation has a uniform FP produced weighted mask B_i(w), individually expressible as a sum of at most one fixed exterior c variable-order classes, each class supplied by explicit linear state data over a fixed-prime chain ring of paid precision. Orders can change with seed and row (fixed for each term once supplied; not adaptively chosen during witness evaluation). For each literal row retain A2494's two conditions:

- sound support: B_i(w)≠0 implies genuine actual decoded marked Val for that row;
- feasible-access coverage: for every fixed indexed FP witness finder h(m,i), eventually on S', every genuinely solved row has some w with B_i(w)≠0.

Run the new extraction independently on each row. There are polynomially many rows in a fixed unary FP roster, so this remains one fixed exterior FP partial pack, locally saturated in D2482. With its same global-safe scalar coverage checker, append negative residual receipt on an infinite feasible refinement, giving the original guarded BRCP pack. No ambient completeness or arbitrary full Val compilation assumed. This relaxes the A2494 **single common order** premise without changing the needed coverage conditions. It does not give BRCP unconditionally or under bare P≠NP. A D2482 impossible local-saturation roster would rule it out under that separate hardness premise.

For loss-free ROOT2199 unramified interpolation with M+1 nodes, absorb each scalar weight into the term's final functional and flatten its free extension module of rank e into base-ring coordinates. A base-linear final projection is allowed. Group evaluated terms by variable order via block-diagonal sums. If there are at most fixed c distinct order classes, total state dimension ≤eΣ_j r_j and the mixed-order theorem extracts actual support witnesses at the full precision even if different classes heavily interleave across the same cut; no r^{switches} common-order conversion. Node generation, degree and arithmetic are charged in **explicit** sizes; M=m^{d(m)} with diverging d, or c growing unboundedly, still do not imply exterior FP.

This does not contradict A2502: that result bounds **one** common-order exact-support representation or its induced same-cut width. A finite mixed-order sum can have huge width across every cut despite being individually tractable, and the recursion uses partial restrictions/dependencies rather than a single globally small cut. Whether actual arbitrary proof sources supply the needed finite-order selected support maps is open. The theorem permits proof-sensitive support selection and does not demand full witness set retention.

## 4. Proof-relevant zero certificates and EF replay (external compiler argument)

Specialize p=2. The zero algorithm's successful recursion can be recorded as a finite certificate tree: each node records actual prefix sets, constant state coefficient equalities (1), recursive zero certificates for the B relations (3), and actual final scalars. For fixed exterior c its full tree, total explicit bit data and computations are polynomially bounded in input data by the recurrence above. No semantic equality oracle. On rejection, no proof of zero claimed.

By induction on c, the A2510 dyadic constant-matrix EF arithmetic templates give polynomial-size EF proofs of every verified relation (3), because each recursive node is a zero identity over a sum of fewer terms in their own respective orders. A relation (2) has an explicit polynomial EF derivation from (1): run the finitely many suffix states from fixed prefix initial values and prove their indicated linear combination is preserved at each common suffix step using the actual input bit case split and constant matrix arithmetic. Thus derive corresponding F relation for each kept prefix.

To avoid exponential substitution in the final step, introduce extension gates for the coordinate vector C_j(w) of the actual prefix, initialized on empty prefix and updated using the recorded coefficients selected by the current actual bit in π_1's order. For each kept prefix q at depth j, create its explicit F(q,suffix(w)) circuit (all fixed earlier variable values, remaining original variables); all of these are polynomially many circuits. Inductively derive

```
 F(w) = Σ_{q∈K_j} C_j(w)[q] F(q,suffix_j(w)).
```

At each depth, split on the next actual bit, use the fixed proven relation for each kept prefix, substitute its recorded γ, and rearrange sums. Here products of symbolic coordinate and suffix scalar values can be avoided by first using the equalities in the abstract sum proof, but to fully formalize the displayed circuit rewrite one needs polynomial EF proofs of symbolic ring distributivity as well; A2510 previously handled **constant** multiplications only. A safer polynomial EF replay uses *Boolean equality to zero* backward induction directly: at depth n every kept F(q)=0 by constant evaluation; if all next kept restricted functions are identically zero (already proved with suffix variables free), each current kept prefix and each next bit has F(q,b,t)=Σγ F(next,t)=0 by constant multiplication and the previously proved relation. Propositional case split yields F(q,b,t)=0 with b free. This uses no product of two free arithmetic values, and shares each next-layer proof by extension gates and explicit substitution of the immediate Bit variable into the already specified restricted circuit. With a fixed variable set at each layer, both cases use the SAME next-layer suffix variables; not exponentially many different suffix substitutions. Then empty prefix gives F(w)=0. This is a mathematical EF compiler construction, not a historical EF text generator or object-proof kernel verification.

Given an **independently supplied actual EF coverage proof** Val(F_raw,w)⇒B(w)≠0 (opposite to positive sound support), combine with zero identity to refute F_raw in polynomial EF size as A2510. Thus for fixed finite order classes the geometric certificate can be proof-relevant on full UNSAT coverage. BRCP computational safety alone does not supply ambient proof of coverage; positive extraction and negative proof-system applications are distinct. An EF lower bound implies expensive/absent certificates; a certificate/rank lower bound does NOT imply EF lower bound without converse source normalization.

## 5. Oliveira implications and remaining limitations

Oliveira [arXiv:2504.04416v1](https://arxiv.org/html/2504.04416v1), OP5.3 and Thm 5.4: EF superpoly lower bounds imply nonproof of every fixed correct SAT solver in PV1. This theorem supplies certified geometric refutations→EF, not EF→geometry. It cannot yet convert a rank obstruction to arbitrary EF lower bounds or solve 5.3. Under P≠NP standard model already gives that negative direction; BRCP targets the opposite positive consistency. OP5.8 still requires the specified circuit classes, disagreement measure/count and stronger-theory transport, not merely deterministic existence of one Boolean witness. Fixed-order-class certificate may apply to an actual circuit source only after paid source selection and appropriate coverage/count transfer. Thm5.16's fixed k and **all h** a.e. lower-bound quantification is not supplied.

OP5.15 (S₂¹ EF superpoly lower-bound nonproof): the new zero-certificate compiler expands the class of geometry available for A2510's explicit model criterion, but still needs a model with actual coverage/proofs for all sufficiently large internal tautologies and cofinal log-length comparison to its internal degree (n^{d}≤n#n if |n|≥d). No such model is obtained here. No theorem of unconditional ordinary complexity-class independence.

## 6. Verification

- MixedOrder.lean, Lean 4.26.0 pinned: 4 printed audits (one axiom-free, no sorryAx), explicit modular linear combination annihilation, backward dependency zero theorem, nonzero branch, sound actual witness extraction. Does not implement the entire mixed-order algorithm or EF calculus in Lean.
- controls.py: actual recursive mixed-order algorithm with prime-power pivot coefficient solver and state-width pruning, no residue-field conversion; 64 exact small mixed-order identity/witness checks incl cancellation; 72 literal historical marked Val identities and 12 mixed-order actual SAT/UNSAT witness tests, using real clause-state automata plus canceling scalar products in varying literal orders; 2,512 recursive zero-test calls, 2,209 paid dependency checks. Finite controls not a proof of asymptotic cost. They include nonzero values invisible mod p. Same raw checker Q.val used, not a fabricated solver.
- No commits or pushes; no claim of literature novelty over all mixed-order ring identity testing. The project-specific gain is deterministic actual Boolean witness selection and proof-relevant zero replay at full prime-power precision with a fixed number of order classes, relaxing a previous concrete ATA structural restriction.
