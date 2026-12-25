# R26 · One pure negative presentation beyond every fixed subquadratic power

R with PI. Revision 1 for independent audit. Dependencies [L22](../L/cycle22.md), [X24](../X/cycle24.md), [X25](../X/cycle25.md) and [R25](cycle25.md). This is a proposed nonproof in the specified weaker arithmetic, not a NoRef₂ proof, independence over PV₁, or a claim of ordinary truth for the capped sentence.

## Statement

Fix the v1 checker and the marked negative tableau test of L22. There is one explicit pure bounded-number-definable integer B(m), with log₂ B(m)≫√(log₂ m) and log₂ B(m)=o(log m), such that writing N=⌊m²/B(m)⌋ the sentence

    ∀E ∃Y [Good(Y) ∧ n(Y)≤N(m(E)) ∧ ∀Z ¬Succ(E,Y,Z)]

has no proof in T₀ of L22 or its ordinary V⁰ reduct. A falsifier would be a proof in either stated theory for the specified cap. The nonstandard-model argument uses no internal asymptotic estimates. In the standard structure N/m^β tends to infinity for every fixed β<2. The fixed-power caps are also covered directly since the following finite-dialogue construction works unchanged with any smaller bound. No inference of an internally proved comparison of the two caps is needed.

### PI's common-multiple certificate

Use 1 by default. Otherwise B(m) is the greatest b≤m such that some integers r,c,x,y≤m have r≥1, c≥b, y≥1 and the following properties.

* Every i from 1 through r divides c and each 1+i c divides y.
* Let a_i be x modulo 1+i c. Then a₁=2, a_{i+1}=a_i² for 1≤i<r, and a_r=b.

All quantifiers are bounded by m or fixed polynomials in m. Remainders use a quotient and residue, each ≤m. Test maximality by excluding larger admissible endpoints. For m=0 the default remains 1. The cap can use n·b≤m² directly. This construction does not require BIT, logarithms or a string sequence as a primitive.

For distinct i,j the two moduli are coprime. Their common divisor divides j−i by elimination and thus c by the first condition. It must be one. Therefore m≥y≥∏_{i=1}^r (1+i c)≥b^r, and b=2^(2^(r−1)) whenever there is a certificate. For a lower bound choose t the largest power of two ≤(log₂ m)^(4/5) and r with 2^(r−1)=t. Set b=2^t and c=b·r!. The modulus product has logarithm O(r(t+r log(r+1)))=o(log m). Use that product for y and take x below it with the prescribed residues by the elementary Chinese remainder construction. Explicitly, sum each desired residue times the product of all other moduli times its inverse modulo the remaining modulus, then reduce by y. Each desired residue is at most b, below its modulus. Thus log₂ B(m)≥(log₂ m)^(4/5)/2 eventually. The maximizing r tends to infinity, so B(m)=m^o(1) by the common-multiple bound. The specific exponent 4/5 is only used in this external lower estimate.

## Parameters and physical budget

As in X24, for each fixed finite dialogue of J shallow terms it suffices to produce arbitrarily large actual successful tables. Take q through even binary powers, w=log₂ q, m=m(q), B=B(m), λ=log₂ B. Write b for the local index width only below. In estimates every fixed polynomial in w is B^o(1), and w/λ=o(λ). Fix for example a=1/100 and δ=1/10000 and use

    H=⌊B^a⌋,    W=largest power of two ≤q/B^(2a),   k=⌊log* W⌋,
    M₀=largest power of two ≤q/B^(3a),   p=B^(−δ),
    G=2^⌈2δ λ⌉,   D=⌈3w/(a λ)⌉,   T=⌈20w/(δ λ)⌉.

T here is a decision-tree bound. The actual native deadline remains (n+2)². Both D,T are O(w/λ) and 2^D, 2^T are B^o(1). In particular D is **not fixed**. The repairs below avoid a circuit of depth D or size m^D.

Use R25's short arm through H. This uses one common H-bit record per stage with individual PMM slots of width W, the input-length span on tape B controlling how many are read. Through h=⌊w/4⌋ retain the fixed trie. For H<n≤N and the least power of two t≥√n, use the X24 record of 2t fields of b=⌈log₂(t²+1)⌉ bits, rounding the total stream length L_t up to a power of two. Extra entries are dummy bits. The sum of L_t is O(√N w)=q B^(−1/2+o(1)). Each stage and scale has its own M₀-bit raw area, divided into chunks of D arrays of L_t groups of G bits. Use the largest power-of-two chunk count fitting that area. Its value is at least B^(1/2−3a−2δ−o(1)). Distinct phases, cases or state copies of a raw query use the same logical variable throughout.

### A public list of shift tuples

In one chunk call each of its D L_t physical groups clean or spoiled. For any pattern with ≤L_t B^(-a) spoiled groups, independent uniform cyclic shifts of the D arrays fail to offer a clean group to a given output bit with probability at most B^(−aD)≤q^−3. Indeed in each array the shifted location is uniform and at most L_t B^(-a) positions are spoiled. Union over L_t gives probability <1/2 of any failure for large q. There are at most 2^(D L_t) possible patterns. Hence some list of P_t=2^⌈log₂(D L_t+1)⌉ independent shift tuples contains a working tuple for every such pattern. This is a union bound on the event that **all** tuples fail. Fix such a public list before choosing any raw background. No uniform algorithm for finding this list is used.

A header now gives only a chunk number and a tuple index, O(w) bits total per scale. Hide each bit behind a separate width-W PMM slot. The native controller reads the index by a binary tree with P_t leaves and writes the chosen D shifts to its register strip using O(P_t D w) states per scale, once per stage if necessary. Fixed-width paths have common length. Sum over t to get O_J(D² w ∑_t L_t)=o(q) states. The raw address trees use O_J(w M₀)=o(q) states. The PMM chains use O_J((H+w²)W(k+1))=o(q). The trie, dispatcher and poly(w)-sized register control fit the remaining space. State zero and the fixed short branches retain their initial timing. The register strip now uses O(Dw)=poly(w) cells. It is built as part of the long branch, not initialized for the short clocks.

### Runtime and traces

At stream position l read the G bits in the group with index (l+s_d) mod L_t of each array d on the chosen chunk. XOR them all into a single control bit. The tentative draft of n bits, equality comparisons, cleanup and successful output are as in [R25](cycle25.md). Full binary address strips, shifts, counters and all D integer offsets cost at most w^e per elementary lookup for a fixed e, by using fixed-width sweeps, even if each offset lookup scans the whole register strip. A single repeated arithmetic routine suffices for all d≤D. No separate address tree per current draft bit, group, or array is needed. Time on H<n≤N is bounded by O_J(n L_t D G w^e+n poly(w)). Its ratio to n² is at most B^(2δ−a/2+o(1))=o(1). Short clocks through H are separately bounded as in R25. All arithmetic can be scheduled to depend only on the fixed size, n, active header and loop positions. Malformed values produce bounded tentative drafts, verified before emission.

When synthesizing a success through an earlier stage, fix its **original** raw contents and header matrices. The active headers can be enumerated jointly for fixed J at polynomial cost, since each contains only O(w) bits for a given n. This fixes all addresses and head schedules. Each physical group differs by at most one unknown bit from its fixed background. The parity of any partial traversal of one group is its known background parity XOR a single OR of differing positions. At any time only D such unknown indicators enter the current stream parity. Their XOR can be tabulated by an OR over at most 2^D conjunctions, polynomial size and fixed depth. This is essential when D increases. All other flags, traces and earlier success choices use [R24](cycle24.md) and R25. In particular each verified literal resumes at a public token boundary. No unbounded-depth gate follows D iterations. The syntactic threshold test and record targets are AC⁰ even though the prescribed cap need not have a fast uniform constructor, since the exterior families are nonuniform and the cap is fixed for each q.

## Raw installation with a growing decision-depth bound

Use X25's invariant. The original data for all stages are independent. At stage j fix all original earlier data, also their auxiliary masks and probes. The earlier installed values are recomputed as functions of all still-variable data. They are never treated as additional independent inputs. The monitored vector consists of earlier sparse prescriptions and the records required by the synthetic dialogue through j, of total length at most q B^(−1/2+o(1)). A prescription records header values, short endpoint targets and, at each scale, one possible flip per output position with a board, ordinal and no-flip option. These data suffice because groups for different positions are disjoint and there is no other physical edit. On every off-promise computation define a fallback with no flips and valid headers. Conditional on earlier original data, the monitored bits are AC⁰ in stage j's original bank data, with future variables treated as independent parameters. Depth may depend on J and on the specific dialogue. It is a fixed constant because j does not grow with q.

Apply independent p-stars to the current raw banks, fixing other positions to their original fair bits. Conditional on other original stages and the current PMM data, [criticality, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) bounds the probability that a given restricted bit has decision depth above T by

    (p·poly(w))^T ≤ (B^(−δ/2))^T ≤ q^−10

eventually. The same T works for every stage, since λ/log w tends to infinity and the finitely many circuit exponents are fixed before taking q large. All restricted monitored bits thus have depth ≤T except with probability o(1). Every group has a star except with probability at most O_J(qw exp(−pG))=o(1).

**Support detector repair.** The direct enumeration of all weight-2T fillings in X25 is too large here. Instead choose q³ fresh independent fair fillings of all potential raw positions at the current stage. Use these as probes for the stars, retaining the same fixed coordinates, and test each filling and each of its one-star neighbors for a change in each monitored bit. On any fixed restriction and fixed auxiliary inputs, a relevant variable of a depth-T Boolean decision tree is witnessed by a pair of paths of total length ≤2T. A fair filling agrees with their compatible values off that variable with probability at least 2^(−2T). Either value at the variable suffices for the flip test. Consequently the probability of missing it is at most exp(−q³·2^(−2T)). Union over all monitored bits and variables still gives o(1). No false positives occur. In particular the probability bound is over the actual background law and independent probes, without a false union over every possible future valuation. Probes can be fixed by averaging at the end together with all other original variables. For each fixed current bank, mask and probes these parallel comparisons form polynomial-size AC⁰ functions of all remaining variables, since the q³ budget is fixed and changing the number of inputs to an AND or OR does not increase its depth.

On good events the number of marked stars is at most

    2^T q B^(−1/2+o(1)) = q B^(−1/2+o(1)).

Each marked star spoils its physical group. In each scale some chunk has ≤L_t B^(−a) spoiled groups by averaging. Otherwise the number of spoiled groups exceeds order

    M₀ B^(−a)/(DG) = q B^(−4a−2δ−o(1)),

contradicting the global count. The public tuple list supplies a simultaneous clean hit for every position on that chunk. To choose a valid pair of indices enumerate chunk and tuple index, test the AND over positions of existence of an array with a clean group containing a star, and take the lexicographically first successful pair. This uses polynomial size and fixed depth. No approximate counting of spoiled groups is required.

Select the first available group per position and flip its first star only on a mismatch with the target parity. Conditional on the original current raw data, these base parities are table constants for each possible pair of indices. Each position has a disjoint choice, so the one-flip promise holds even if the detector failed. No marked coordinate is edited. On the good event, every monitored bit remains unchanged under all these edits, since the detected support included every relevant star. The raw prescription, targets and earlier recomputed prescriptions are AC⁰ in current PMM and future data with the current original raw bank, masks and probes fixed. This finishes the induction step used in X25 before changing PMM endpoint values.

## Header installation

Proceed as in [X25](../X/cycle25.md). At a given slot fix all other original data, including original raw banks, auxiliary masks, probe fillings and earlier endpoint addresses. Monitor the relevant pre-edit prescriptions and the target tuple recomputed after the current raw edits and prior endpoint changes. The number of monitored bits can conservatively include the selected raw chunks, giving q B^(−1/2+2δ+o(1)) bits. Original full raw banks are **not** in this vector. If changing a terminal bit alters an earlier prescription, it is detected directly. If all relevant earlier prescriptions remain unchanged, a virtual flip implements the same change as the actual edit in the recomputed targets. No synthetic reply through stage j−1 consults a matrix of stage j. Thus neither list membership nor target computations use the tested endpoint as a free parameter.

Average sensitivity gives an expected list length at most q B^(−1/2+2δ+o(1)), with polynomial factors in w absorbed. The ratio to W times any fixed power of w tends to zero. The relabeling and amplification proof in [X14](../X/cycle14.md), with the [Rossman §1.4 full-permutation extension](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6), applies since m=poly(W) and k tends to infinity. Sum the resulting single-slot estimate over O_J(H+w²) slots. This costs

    B^(−1/2+3a+2δ+o(1)) = o(1).

No estimate conditions on prior installation success. Union over the fixed J stages and both types of errors. Some realization therefore gives the full sequence of successful edits. The final actual dialogue agrees with the staged one by the target-stability argument of X24, including attempts repeated at later stages. The same finite-fragment compactness and bounded-number absolute term hull of X24 then refutes the capped negative sentence in a model of the stated theory.

## Review limits

This is an analytical argument. New checks needed are the use of a common multiple in the cap, the detector's off-promise behavior, the hardwired tuple list size, the distinction between D-bit truth tables and tables for arbitrary G-bit parity, and the original-law order of conditioning. The inherited controls in `python3 -B verify.py --lean` do not certify this compiler. A next test is to decrease the gap B while retaining a polynomial number of probes and enough spare coordinates after a depth-T restriction. Neither the argument nor standard soundness claims the opposite nonproof for this cap.

## R26b · Average support suffices for every superpolylogarithmic subpower gap

For the finite-dialogue statement one can use **any** integer function B(m) with B(m)=m^o(1) and B(m)/(log m)^d→∞ for each fixed d. For the logical consequence require the capped predicate to have a pure bounded-number graph as before. This relaxation only requires λ/log w→∞. The previous example remains valid. The following change matters when λ does not dominate √w.

Keep the same a, δ, p, G, H, M₀, W, T and D. Then T,D=O(w/λ)=o(w), so 2^D is polynomial in q and the q³ probe list still catches all depth-T dependencies except with negligible error. The factors 2^T and 2^D may no longer be B^o(1). The truth table for D inputs enters circuit size only, not the state count, number of monitored outputs, or native time. In particular its size still admits a fixed polynomial exponent. The native machine computes those parities by sequential scans.

Replace the worst-case support count by the following average estimate before conditioning on the good event. For one monitored bit let d_ρ be its minimum restricted decision depth on the random p-restriction. Conditional on the other original data, criticality gives Pr[d_ρ≥s]≤z^s with z=p·poly(w)=o(1), uniformly over bits. A binary decision tree of depth d_ρ has at most 2^(d_ρ)−1 internal nodes. Thus the expected number of distinct relevant stars of this bit is at most

    E[2^(d_ρ)−1] = ∑_{s≥1} 2^(s−1) Pr[d_ρ≥s] ≤ z/(1−2z).

Summing over a fixed padded count Q≤q B^(−1/2+o(1)) of monitored bits bounds the expected union of supports by o(Q). For Q>0 Markov's inequality shows that, except with probability o(1), it is ≤Q. For Q=0 the conclusion is immediate. This uses neither independence between outputs nor any conditioning on a successful detector. Keep the separate depth-T and probe events for finding the union by shallow circuits. Their error estimates are unchanged because (p·poly(w))^T≤q^−10 and 2^(2T)=q^o(1).

The old bound on spoiled groups therefore still holds. Every other cost or probability comparison uses only fixed powers of w times powers of B, the public tuple list of size O(DL_t), and the condition λ/log w→∞. Thus all remaining arguments apply. This also establishes the stronger probability estimate needed when the criticality constants depend on the particular finite fragment. A fixed power of log m chosen independently of all dialogue depths is not covered.
