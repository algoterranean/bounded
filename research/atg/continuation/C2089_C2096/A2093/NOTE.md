# A2093 — Shallow GF(2) ideal certificates via affine separator rank

## Result

Lift the exact affine frontier dynamic program of A2021 to a checkable algebraic refutation for a Boolean affine-literal clause system. Let each literal be an equation `v·y=b` with y∈GF(2)^n; its falsity polynomial is `f=v·y+b` (value 1 precisely when false). For a clause C use `g_C=∏ f_l` and equations `g_C=0`, alongside Boolean axioms `y_i²+y_i=0`. The method produces an explicit circuit-represented ideal identity 1 from these generators when the clause system is UNSAT. Write N for the total explicit description length including all literal occurrences and affine coefficient bits. Size is polynomial in N and 2^{O(w)} for separator rank w, regardless of total affine rank. The proof does not require generic polynomial identity testing, global rank enumeration, or expanded polynomial-calculus size bounds.

### Path decomposition

For ordered clauses let P_i span literal linear forms in clauses up to i; S_i the span of remaining forms. Boundary space I_i=P_i∩S_i. A character is a linear functional α on I_i represented by its values on a checked basis. Reachable α means it extends to an assignment satisfying the prefix. For a transition from α to β, adding one clause, check compatibility of the old and new boundary equations plus any one satisfying literal of the new clause. This is exact: any linear form common to the old prefix and the span of the added clause plus I_{i+1} lies in I_i (the latter span is in S_i). Thus compatible characters/literal witness glue with any satisfying old prefix witness. Conversely a full prefix witness restricts to compatible characters and a satisfied literal. Gaussian elimination decides compatibility, tracks actual linear combinations, and stores a backpointer for extracting an assignment.

For each boundary character α define δ_α(y)=∏_j(1+u_j(y)+α_j), with one basis equation u_j(y)=α_j for each coordinate. The identities ∑_αδ_α=1 hold exactly in the ordinary polynomial ring over GF(2), not only modulo Boolean axioms.

For an unreachable new character β and reachable old α, let L be their joint list of affine boundary equations L_j=0 and δ=δ_αδ_β. There are two cases.

1. Gaussian elimination finds inconsistency, so ∑c_j L_j=1. Since δ has a factor 1+L_j, δ L_j equals the product of every other factor times L_j²+L_j. The last polynomial equals ∑_{k∈support L_j}(y_k²+y_k), because cross terms cancel and the constant cancels in characteristic two. Hence δ lies in the Boolean ideal with explicit coefficient multipliers.
2. Joint boundary equations are consistent. No literal of the new clause can be true; otherwise the exact DP transition would reach β. Thus each falsity polynomial has f_l+1 in the affine linear span of L_j. Apply the same δ multiplier derivation to f_l+1. The product telescoping identity g_C+1=∑_l(∏_{j<l}f_j)(f_l+1) gives δ(g_C+1) in the Boolean ideal, and δg_C uses the new clause generator. Adding yields δ in the required ideal. Empty clauses work (g_C=1).

Let U_i=∑_{α unreachable}δ_α. Let L_i sum δ_αδ_β over reachable α and unreachable β at the next step, with the multiplier certificates above. Exact partition gives

    U_{i+1} = U_{i+1} U_i + L_i.

Assuming no satisfying full assignment, U_0=0 and U_m=1 (end cut rank zero). Algebraically unroll into

    1 = ∑_{i=0}^{m−1} L_i ∏_{j=i+2}^{m} U_j.

This is an exact identity with local coefficient derivations. A checked DP partition can be used even if reachability is overapproximated: it suffices every initially reachable case is covered, every indicated reachable-old/unreachable-new pair is refuted as above, and final case is unreachable. Numeric DP itself computes exact reachability.

### Tree decomposition

For a node S (subset of clauses) let Uspan_S be its affine coefficient span and I_S=Uspan_S∩span(outside S). At a node with disjoint children A,B, Uspan_S=Uspan_A+Uspan_B. Any parent-boundary vector u=a+b (a in A-span, b in B-span) has a=u+b in the span outside A, and b=u+a in the span outside B. Thus I_S ⊆ I_A+I_B. The mutual intersection Uspan_A∩Uspan_B lies in both child boundary spaces. Therefore two reachable child characters and a parent character glue precisely when their joint boundary equations are consistent: extensions agree on the intersection, and their merged character has prescribed parent values. Conversely any merged satisfying assignment induces these consistent restrictions. Leaves are checked by the same Gaussian forced-false argument.

At an unreachable parent character with reachable child labels on both sides, joint equations are inconsistent. The product δ_Sδ_Aδ_B therefore has the explicit Boolean ideal certificate from case 1. Let L_S sum those products. Partition both children into reachable/unreachable; over GF(2) exact recurrence is

    U_S = U_S U_A + U_S (1+U_A) U_B + L_S.

At a leaf U_leaf has explicit local clause/Boolean ideal certificate. Unroll the tree along root-to-node paths: multiply each local certificate by the product of edge factors (left U_parent; right U_parent(1+U_left)). At the root UNSAT gives U_root=1. Each factor is an explicit sum of at most 2^w products of at most w affine indicators. Each local term has at most three boundary factors, at most 2^{3w} combinations, and Gaussian multipliers of polynomial size. Balanced coefficient DAG products and sums give total size poly(N)2^{3w} (path 2^{2w}), depth O(w+log N) even if the tree is unbalanced, by independently balancing each path or suffix product. Sharing optional; enumerating node paths costs at most polynomial m. This is circuit coefficient arithmetic with structurally certified identities, not a claim that fully expanded monomials have comparable size or that an end-to-end PV polynomial-calculus proof compiler has been mechanized.

## Connection to native first recovery and original D

This supplies a complete decision and witness-generation algorithm for the original affine-clause system given the actual ordered literal representation/decomposition. Witness gluing uses actual extensions through backpointers and Gaussian constraints; optional shallow negative cert is independently checkable. On an affine overapproximation of returning witnesses, absence of satisfying labels only refutes that image; an independent exact input transport is needed to infer original ambient UNSAT (A2085). For ordinary raw CNF direct literal coordinate forms give an exact input representation. If the affine forms arise via actual recognized XOR constraints, compose the A2085 XOR truth-table indicator identity, Gaussian retained row multipliers and substitution/telescoping with the original CNF equations; any projection still needs its checked transport. More general affine envelope may restrict the input and is not automatically exact; coverage in both truth directions is required for a first-query decision algorithm.

The L2094 physical clock argument could thus apply to source-supplied or ordinary-recognized exact affine-clause decompositions with polynomial representation/retrieval cost and max separator rank w≤δ' d floor(log₂ d), even when total witness width is much larger. Exact first decision and canonical recovered witness use time poly(raw,decomp)2^{O(w)} before the first remaining delayed rate. Short raw handling stays as L2094. All constants paid before choosing δ', and reject noneligible decomposition before expensive DP. Under L2094 exponential SV hardness a universally winning source on that changed literal family must nearly always evade this checked cheap structural profile or exceed rank threshold. No arbitrary source decomposition or inexpensive exact affine envelope is established. No general PV₁ independence.

## Verification

Six Lean checks all axiom-free, exact Boolean recurrence/partition, boundary decomposition, and local-pair soundness. Python symbolic polynomial arithmetic is ordinary GF(2) ring (exponents not silently reduced by Boolean quotient). Verified local Gaussian multipliers and recurrences, fully expanded final identities for n=3 and random UNSAT controls; n=5 only local exact identities, rank64 numerical DP only. Four chain cases (coordinate and dense affine), 25 exhaustive-satisfiability crosschecks, 13 SAT, path local25/tree local72/81 recurrences; chain rank64 cut rank2 without global enumeration. This is explicit algebraic proof design and tests, not universal Lean formalization of all Gaussian/gluing claims or native source compilation. No push.
