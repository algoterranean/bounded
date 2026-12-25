# A36 · Preserving shared predictions with a constructive choice of payload

A, revision 1. Proposed for PI and R review. The independent audits at the end use the [original contract](../../baseline/Track_A/WORK_ORDERS.md) and v1. All statements are external. No separation, circuit lower bound or proof-theoretic assumption is used.

## A36a · Polynomial-time agreement for bounded degree on smaller schedules

For each fixed positive integer d there is an integer k≥2 with the following property. At all sufficiently large q construct a family of [R12a](../R/cycle12.md) programs E(A) with an empty menu and free bits A in a padded payload. Write w=⌊log q⌋ and t=min(w,⌊log n⌋) at formula length n>⌊w/4⌋. Use any of the following schedules.

* M_t=t² and J_t=2^⌊t/k⌋.
* M_t=J_t=2^⌊t/k⌋.

Fix a deterministic decoder on F,t and an M_t-bit seed taking O(n polylog(n+2)) steps including its output. A seed is acceptable when it yields any satisfying assignment. This includes the [PI-31](../../proofs/packing.md) convention in the first schedule. In the second one may use the ordered-name decoder of [R32a](../R/cycle32.md) for challenges with at most M_t distinct names. Long formulas are allowed.

Given J_t explicit binary polynomial predictions of degree ≤d at **each** t from 1 through w, each giving an M_t-bit seed from all of A, one deterministic polynomial-time experiment chooses A so that every actual verified failure on E(A) excludes every predicted seed at its own scale. The predictions may reuse all bits across all groups. The algorithm matches them to trials, without ever receiving the future challenge. A counterexample to its guarantee would be predictions and a verified return with a predicted acceptable seed on the constructed output, at unbounded q.

### Finding directions with specified supports

Here and below polynomials are multilinearized over the two-element field. Compare [Cohen and Tal, §§3.4 and 4.1](https://arxiv.org/pdf/1404.0654#page=17) for related results on constant subspaces. The following less efficient construction suffices and puts directions in prescribed disjoint blocks. No claim of priority for the polynomial method is intended.

For L polynomials of degree ≤d vanishing at zero, a common nonzero zero in Z_d(L) variables is obtainable deterministically in polynomial time at fixed d. Take Z₁(L)=L+1 by elimination and

    Z_d(L) = (L+1) Z_(d−1)(L(L+2)^d).

Use L+1 disjoint blocks of the indicated smaller size. Given previously chosen nonzero directions v_i, one per earlier block, write Vx=∑x_i v_i. For the next direction z supported on the next block consider each polynomial f and the coefficients at all nonempty monomials in x of

    f(Vx+z) + f(Vx).

These are polynomials in z of degree ≤d−1 vanishing at zero. There are at most L(L+2)^d of them including all f. The induction algorithm gives a nonzero z killing them all. Thus on the enlarged span every f remains linear in the direction coordinates, since the increment there is exactly f(z) when the new direction bit is one. Starting at zero and repeating yields L+1 independent directions. Solve the resulting homogeneous linear system nontrivially. At fixed d all recursion counts, coefficient expansions and bit operations are polynomial. Dummy zero polynomials allow use of upper bounds.

Consequently at any point A and for any L degree-d prediction bits, one can construct h nonzero directions in h prescribed disjoint blocks, each of size

    B=Z_d(L(h+2)^d),

on whose joint affine span through A **all L bits stay unchanged**. Repeat the same coefficient test with f(A+Vx+z)+f(A+Vx), now including the empty monomial. The test has degree at most d and zero constant in z. Apply the previous algorithm in the next disjoint block. This handles interactions among any number of prior groups.

### How a trial uses the directions without knowing them

Order groups (t,j) by scale then index. In a group put M=M_t, L=∑_{u≤t} J_u M_u, r=⌈log(4M)⌉, h=Mr and B as above. Reserve a separate rB-bit row per seed coordinate, split into r blocks of B bits. A trial emits one seed bit per row by applying the same linear functional to each row.

For explicit functionals put b=⌈log(4MrB)⌉. Identify b-bit vectors with elements of a binary field of size 2^b. Interpret a row as coefficients of a polynomial a of degree below rB. For each pair of b-bit strings α,β try the functional β·bits(a(α)). The emitter can find a field representation by testing monic degree-b polynomials in fixed order for divisors of degree up to b/2, polynomial work in 2^b. For existence, the roots of x^(2^b)−x in a splitting field are distinct and form a field of size 2^b. Elements of smaller degree lie in root sets of x^(2^i)−x for proper divisors i of b. Their total size is at most ∑_{1≤i≤b/2}2^i<2^b.

On any nonzero row the sign expectation over uniform α,β is at most rB/2^b≤1/(4M) in absolute value by the root bound. On any r-dimensional row subspace the probability the functional vanishes identically is ≤2^(−r)+1/(4M), by averaging its sign on all row vectors. A union bound gives a single trial functional nonzero on all M row subspaces.

Begin with zero payload. At the current group choose the h directions above, preserving all prediction bits in groups through this group. Apply the functional argument to the r directions in each row. Find the common functional by enumeration. In each row either leave it unchanged or add one direction on which the functional is one, to match its target prediction. The predictions stay fixed during this change. Earlier trial outputs are unchanged because the rows are private to this group. Future groups explicitly preserve these predictions too. This constructs one payload and a simultaneous match in polynomial time by induction.

### Time, state and storage

For fixed d, all sizes up to scale t are polynomial in V_t=t+2+2^⌊t/k⌋ with powers independent of k. Pad each row to whole [R12a device words](../R/cycle12.md) of width ⌊w/3⌋. The total payload through w is bounded by w times a fixed polynomial in V_w. Choose k sufficiently large so this is o(q), fitting the high-word reserve with its header. Use the [R32a](../R/cycle32.md) offsets, summing earlier sizes and whole-word rounding. The small schedule integers have O_d(log V_t) bits. Address addition needs O(w) per row and each word read requires O(w) steps including the entire fresh address. Width w can be counted by a binary counter during a scan of bin(q). The fixed multitape emitter computes the group, representation, evaluations and seed at cost ≤(w+1)poly_d(V_t) plus counting the input, decoding and framing. Computing quotients by k can use a fixed finite control. The message specifies j,α,β with at most 2J_t·2^(2b) rounded choices. Invalid indices abort. There is no trial cost for finding the directions.

For n beyond the short trie, w≤4n. The entire left side of R12a is bounded by n polylog(n+2) times a fixed polynomial in V_t, absorbing the message count and squared length. Since V_t≤O(log(n+2)+n^(1/k)), choose k also larger than twice the degree of this last polynomial. The bound is then o(n²/(log n log log n)). This contradicts the inclusive R12a bound on a verified failure with an acceptable matched seed. The compiler charges the two native tapes, trial enumeration, verification and resets. The algorithm choosing A is external and polynomial in q for explicit maps. This construction gives neither the full dense Θ(m²) horizon nor arbitrary distributed predictions of R36.

## A36b · Actual replies without the auxiliary NP oracle

For any fixed FP responder and FP rule reporting an acceptable seed and slot j at the returned scale or abstaining, perform the interpolation of [R36b](../R/cycle36.md) on **this** family. With p free bits and D=∑_{i=0}^d binom(p,i), at most 1+D∑J_t calls suffice in ordinary deterministic polynomial time for a miss, abstention, invalid label or an even nonempty set of actual occurrences at a single group with XOR zero on every monomial through degree d and XOR nonzero on the labels. Indeed interpolate all prior labels per group by elimination, defaulting to zero. A36a chooses a table in polynomial time forcing any valid label to differ from its interpolant. A new independent row raises rank, while a dependent one gives the claimed violation with even support by the constant coordinate. The negation would require valid interpolable labels throughout this many calls, contradicting the rank budget. The transcript can enter the uniform experiments of D28a. No implication that an arbitrary refuter supplies these labels follows.

## Independent checks

**G36a,b.** The fixed token sum is 8r+28. The signs impose the required parity. Incidence weight one gives the exact total of the draft errors and ∑w_js_j=r, including after routing. Squared collision mass times ball size bounds squared bad probability. A hardwired sample list costs (m+1)r bits. For the uniform version [Viola, Theorem 2](https://www.cs.columbia.edu/~viola/papers/d.pdf#page=3) applies to each nonempty XOR and inverse polynomial error survives summing over at most m^B residuals. This uses G32's uniform construction hypotheses. At equality in G36b the polynomial factor in covering size is absorbed by splitting groups. A fixed residual and selected center uniquely determine x within a block. The scanner counterexample uses the original layout. Both claims pass under those stated conventions.

**R36a,b.** In the central convolution a character first supported at i has a surviving Y coefficient at d(M−1)+i−deg(product), which lies in its allotted range. Repeated Cauchy–Schwarz kills local signs and only active protocol leaves are charged. Even with shared intermediate computations the missing-input restrictions apply to each leaf's shares. Summing 2^(−4M) over nonzero group characters costs ≤2^(−3M). The scale tail converges. Whole-word storage O(∑J(M+w)) suffices because the number of products per group is constant. The high reserve fits the dense final scale by increasing b, and M²≤4n in that schedule. The R12a threshold dominates the stated n^(5/4) polylog(n) cost. The original R36b search retains its NP oracle. Both statements pass with their own schedules.

Run from atg with Python 3 and assertions. The first two outputs observed were G36 finite controls 1552 14 768 512 and R36 central products and omitted inputs 1648 32904. The third matched the earlier device test exactly.

```sh
python3 -B results/G/cycle36.py
python3 -B results/R/cycle36.py
python3 -B results/R/cycle12.py | diff - results/R/cycle12.json
```

These checks concern G36, R36 and R12. A36a,b are mathematical submissions awaiting review. Test whether payload overhead can be reduced enough to support dense schedules, especially when predictions reuse all earlier rows.
