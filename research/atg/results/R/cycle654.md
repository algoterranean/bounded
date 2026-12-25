# R654 — All-miss time normalization barrier beyond padding; exact ordinary-degree size threshold

Dependencies [G631](../G/cycle631.md), [Cycle626/PI218](../../CAPPED_FULL_SEPARATION_626.md), [R630](cycle630.md), [PI219](../../BOUNDED_HIERARCHY_TOWER_642.md), [PI220](../../PRA_ACKERMANN_650.md). Fixed quadratic L₂ remains open at bare PV₁/TV⁰. A uniform all-miss projection of bounded length to binary or succinct full-clock forms cannot work under P≠NP, even without padding, simulation fit, and allowing access to complete actual quadratic-failure traces. For ordinary unary exponent we derive an exact projected-size threshold. Proof-specific selected-refuter transformations remain open.

## 1. Exact normalization hypothesis

Write Q(G)=(|G|+2)^2, Good(Y) for original genuine raw F plus genuine checking assignment, and Fail₂(B,Y,Z) for original full checked chronological Q trace Z with ¬Succ. This means the genuine failure of the actual native run by its inclusive deadline; invalid tables follow frozen defaults.

Suppose uniform standard FP compiler C(E,D) (producing encoded native table) and FP projection P(E,D,Y,Z), where D represents a positive polynomial degree d, satisfy: for every actual E,D and every genuine Good(Y) and actual Fail₂(C(E,D),Y,Z), the output Y'=P(E,D,Y,Z) is Good and has no genuine verifying success of E by its full ordinary clock (n(Y')+2)^d. This is precisely the standard semantics of the PI218 saturated negative, R630 binary early negative, PI219 tower early negative, and PI220 Ackermann early negative with corresponding degree representations. The universal tail may equivalently be stated using their actual successful early trace and clock comparator. A sound internal universal proof of such a projection suffices for this external hypothesis.

Projection may use actual table, checking assignment, full actual failed trace, and any uniformly obtainable additional records of polynomial total length and computation cost. It need not decode padded inputs, lift a witness, use E as oracle, map every positive input, or relate raw lengths. Only every genuine quadratic miss must project to a genuine full-clock miss. This is stronger than G631's total full-clock compression obstruction. A transformation specialized to one hypothetical proof-derived selector need not satisfy this universal property.

## 2. Fixed actual exhaustive solver

Fix ordinary native program B_exh for exhaustive SAT search on original valid unary-name raw formula F. Parse true clauses; extract actual distinct occurring names (holes allowed); enumerate assignments to those names, test satisfaction; upon success emit full dense assignment of length max name, zero-fill absent names, accept. Unsatisfiable or malformed rejects; empty conjunction handled directly. This is one genuine finite native program, independent of the degree parameter, with ordinary fixed polynomial native overhead. Output length max name ≤ raw length n because names unary. It never accesses the separate checking assignment. On all positive inputs a genuine verifying accepting halt exists.

There are fixed c,C≥1 such that its successful time is bounded by

    T_exh(F) ≤ C(n+2)^c 2^(c r),

where r is number of distinct occurring positive names. A fixed multitape parse/verify/enumerate algorithm does polynomial work per assignment; fixed native two-work-tape block simulation has polynomial overhead, absorbed in c,C. For r distinct positive names the sum of unary stroke counts is at least 1+...+r; each stroke costs three bits, so 3r(r+1)/2≤n, hence r≤sqrt(2n/3). Extra syntax only increases n. Sparse giant names do not undermine the count because enumeration uses only occurring names; output fills gaps at O(n) cost.

## 3. Uniform arbitrary-miss projection to succinct full clocks implies P=NP

Suppose §1. More generally let degree family D_N be FP constructible with |D_N|=poly(N) and represented degree d_N eventually exceeding every fixed polynomial in N.

Given any raw G length N, form D_N and C(B_exh,D_N). Simulate its actual native table on G through Q(G) inclusive and accept iff actual emitted output verifies. Table compilation/size, simulation and verification are polynomial in N. Negatives/malformed never verify.

If G is positive but the wrapper genuinely fails by Q, existentially choose any actual checking assignment a to form Good Y=(G,a). Supply genuine complete failed Q trace Z. The SAT algorithm does not need to know a, Z or perform P; they are only used in the correctness argument. Assignment length ≤N and actual trace length polynomial in table, pair and Q, as are any permitted auxiliary records. The FP projection yields Good Y' with raw size n'≤p(N) for a fixed polynomial. B_exh actually succeeds on F' within 2^{p_1(N)} for fixed polynomial p_1, by §2. For all large N, d_N>p_1(N) and ordinary clock (n'+2)^{d_N}≥2^{d_N}. Thus genuine early verifying success occurs within the full clock, contradicting the assumed projected full-clock failure. Therefore wrapper solves all positives at sufficiently large N. Finitely many small N handled by exact exhaustive search/hardwired finite truth table. Native raw SAT is NP-complete, so P=NP.

For ordinary binary exponent choose d_N=2^(N−1) using N actual bits (constant marker overhead), as in R630. For tower and Ackermann index choose H length N: d_N rapidly dominates polynomials. Ackermann even fixed level ≥3 gives exponential in N, and monotonicity across levels follows from recurrence/inflationarity. No stronger PR domination theorem needed for this obstruction. Under P≠NP the §1 universal projection cannot hold for any of these formulations. This does not rule out all proof implications or selected-proof-only transformations. No padded image, simulation fit or witness lifting was used.

## 4. Necessary quantitative floor for ordinary unary degree

For PI218 unary d=|D|, uniform FP projection output may grow as arbitrary high-degree polynomial in d, so §3's domination need not hold. But any genuine Good F' full-clock failure on fixed B_exh must satisfy

    (n'+2)^d < T_exh(F') ≤ C(n'+2)^c 2^(c r'),
    c r' > (d−c)log₂(n'+2)−log₂ C.

The first inequality strict because success at the inclusive clock counts. For sufficiently large d, c+log₂ C≤d/2 and log₂(n'+2)≥1, so r' > d/(2c) log₂(n'+2). From 3r'(r'+1)/2≤n',

    n' > 3d²[log₂(n'+2)]²/(8c²).

Initially n'≥constant·d²; for large d, log₂(n'+2)≥log₂(d+2). Hence every such actual miss on this one source has raw length Ω(d² log²(d+2)). This is not a SAT-time lower bound: it follows from a fixed correct exhaustive upper algorithm and required genuine clock failure.

If purported all-miss normalization to unary full degree ensures final projected raw length ≤K(N+d+2)^2 on the charged actual inputs of §3, take d=N+2; n'=O(d²) contradicts this floor for large N. The decision proof then gives P=NP. More generally, if n'≤K(N+2)^α(d+2)^β with β<2, choose polynomial unary d=(N+2)^s for integer s>α/(2−β), so n'=o(d²). A bound O(d²) independent of N on any polytime schedule d≥N also suffices. The final raw output bound must include dependencies on actual failed trace etc. Arbitrary FP may have larger β; this is a restricted unary obstacle, not general impossibility. Distinct-name argument uses real source syntax, not a tagged family.

## 5. Exact surviving gap

A hypothetical bare proof of L₂ gives fixed FP r and actual correctness proof. A projection might only work on its actual selected reply r(C(E,D)), not on arbitrary genuine wrapper miss. Then §3 cannot instantiate arbitrary positive G, so does not rule it out. A standard FP selector of true full binary failures would itself contradict PI218/R630's direct general universal FP proof (if its correctness is added as a true open universal axiom). Therefore a proof-dependent route needs an essential use of original bare source derivation, not just verification of any legal selected miss.

A sufficient surviving target would be a proof-derived finite strategy in the exact open full-clock guard matrix with genuine selected Y and actual checked replies, or a direct contradiction exploiting the bare correctness derivation. No such construction established here. Before claiming a uniform arbitrary-failure projection, test the exact d²log²d raw-size floor on the fixed exhaustive source for unary degree, and general barrier for succinct degree. Fixed L₂ remains open; no new source fixture or synthetic controls needed.
