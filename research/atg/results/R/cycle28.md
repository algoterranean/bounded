# R28 · Force rank against all alternative solutions on the actual transcript

R, revision 1, proposed proof for independent review by PI and E or X. Original v1. Dependencies [R12a](cycle12.md) and its verified-dispatch implementation, with an empty initial menu. Motivation [PI-24](../../proofs/rank.md), [R22a](cycle22.md). No P ≠ NP, circuit-depth, uniform-selector or selector-time hypothesis is used. The sampling is an external construction before each query. The responder can see the entire changed program.

## R28a · Statement

Fix an integer d≥1. For each sufficiently large q put w=⌊log₂ q⌋. For formula length n>⌊w/4⌋ set

    t = min(w,⌊log₂ n⌋),     a_t = ⌊t/(8(d+1))⌋,
    M_t = 2^a_t,               r_t = ⌊t/3⌋.

Fix one deterministic multitape decoder D, taking F, t and M_t bits v, returning an assignment in O(n M_t polylog(n+2)) time on these inputs. Cost includes all accesses and preprocessing. It has no table or advice access. A malformed answer simply fails verification. Put

    C_F(v) = V(F,D(F,t,v)).

Call F admissible when this Boolean predicate on M_t bits is expressible by a CNF of width at most d, allowing the constants. This condition is semantic. For instance D can compute signs, bucket indices and default bits from F and t, then fill **every** position through the actual maximum variable index by a signed bucket bit or a constant. In that case every width-d input is admissible by literal substitution. Every position with no bucket has a specified default. No unknown variables are left to be existentially completed. Some wider inputs are also admissible.

There is a deterministic external driver making at most

    1 + ∑_{t=0}^w M_t r_t

calls to **any** selector on valid q-state programs. One of the following occurs.

1. The actual response fails W₂.
2. A verified response selects a nonadmissible formula.
3. At some single scale t, the actual verified formulas in that transcript admit **no** common binary linear subspace of dimension ≤r_t meeting every solution set {v : C_F(v)=1}.

The third alternative includes a formula with no decodable solution at all. When every set is nonempty it means the minimum rank of a matrix choosing **any** acceptable seed row per occurrence exceeds r_t. This follows by taking the row span in one direction and choosing one point per intersection in the other. The supplied assignments impose no constraints. A falsifier would defeat every such driver at unbounded q with all responses verified and admissible and a common admissible low-dimensional span at each scale even at the end. The negation does not require the same span at different q.

Thus any arbitrary selector promising admissibility and this joint low-rank property throughout its actual response range must miss a real table. A finite adaptive transcript suffices to certify the obstruction to the promise. This statement has no length ceiling, even when n exceeds every fixed power of m. For n≥q, the feature dimension and the required rank stop growing with n.

## Proof

### Learn a family of possible subspaces

At scale t keep a finite set S_t of M_t by r_t binary matrices. Initially keep all 2^(M_t r_t). The surviving matrices B are those for which each earlier admissible formula at that scale has some v=Bz with C_F(v)=1. The coefficient vector z can differ from formula to formula. Rectangular matrices with dependent columns allow every subspace of dimension ≤r_t. Scales not reached by n>⌊w/4⌋ may be left unused.

At any current scale write M=M_t, r=r_t and choose

    K = 2^((d+1)(a_t+2)).

A width-d predicate is a conjunction of a subset of at most P=∑_{i=0}^d (2M)^i possible ordered clauses, including the empty clause. There are ≤2^P predicates, regardless of the original input length or the complexity of the map F↦C_F. Here K>P. If S_t is nonempty there exists a list B₁,…,B_K in S_t such that for every such predicate C,

    |{B in S_t : ∃z C(Bz)=1}| ≥ |S_t|/2  ⇒  ∃j,z C(B_j z)=1.

Indeed K independent uniform draws with replacement miss any one such event with probability ≤2^−K. Sum over predicates. Existence holds afresh for every S_t, including sets chosen by the earlier responses. Take the lexicographically first valid list. Equivalently greedily cover the still-unhit heavy predicates by a matrix meeting at least half of them. This exists by averaging over S_t and finishes after K draws since 2^P 2^−K<1. Fill unused positions by repetition. No approximation or uniform convergence input is needed.

### Store the samples in a real program

Use the R12a auxiliary data area for all scales simultaneously. Each matrix row uses a fixed number of words of ⌊w/3⌋ bits, since r≤⌊w/3⌋. For direct addressing one may reserve one word per row even when r=0. The total word count is

    ∑ K_t M_t ≤ O_d((w+1) q^((d+2)/(8(d+1)))) = o(q).

This fits the δm-bit data allowance, including padding and the length header, for all large q. Use an auxiliary length of 2^w bits, below δm eventually and long enough for all sample bits. The self-delimiting length and alignment padding up to the first whole device word are computable from w. Pad all unused bits with zeros. No free data port is granted. All requests in the trial use the R12a device format.

On any n>⌊w/4⌋ a single fixed trial reads F and bin(q). Its message has the fixed-width sample index j−1 and the r-bit vector z. It calculates t from n,w, reads the indicated matrix and forms v by streaming dot products. It runs D, then emits the required frame for F when the output verifies. Reconstructing F and checking V by unary walks costs linear time on the successful output. Every full word request costs O(w), including the serial address and returned value. The scale directory need not be scanned. With e=⌊t/(8(d+1))⌋, each scale uses 2^((d+2)e+2(d+1)) consecutive words. Compute its offset by summing O(t+1) shifted powers on O(w)-bit strips. Computing w, the length header and the padding offsets takes O(w polylog(w+2)) by binary counting and elementary short divisions. Index arithmetic, repeated retrieval, dot products, scratch and framing cost at most

    T=O_D((w+n) M_t polylog(n+2))=O_D(n M_t polylog(n+2)),

since every verified response has n>⌊w/4⌋ by the trie. Reusing z requires only an O(w)-step rewind per row. The constants are fixed before q. The message length is s=(d+1)(a_t+2)+r_t. Hence

    2^s(s+1)²(n+T)log₂(n+T+2)
        ≤ n^(1+1/3+(d+2)/(8(d+1))) polylog(n+2) · O_D(1)
        = o(n²/(log n log log n)).

This contradicts R12a for any true failure allowing that sampled solution. R12a already pays for the enumeration of messages, interpreter overhead, verification, clearing and the inclusive native deadline. The trial is an ordinary fixed decoder in its theorem. The extra data affect only the payload of the legal compiled table. Its size parameter q is exactly the one presented to the selector.

### Count actual returns

Install every scale's current sample list **before** asking the selector. A verified failure has n>⌊w/4⌋. If it is admissible, no sampled matrix can hit C_F. By the sampling guarantee, keeping only the matrices hitting it gives

    |S_t(new)| < |S_t(old)|/2.

No other set changes. As soon as some S_t is empty we have alternative 3. If all are nonempty then ∑ log₂|S_t|≥0, and each update that leaves it defined decreases it by more than one. This proves the bound. Subsequent calls need not preserve earlier failures on the new table. Each earlier formula in the rank calculation is the one actually returned on its own query.

## Costs, limits and tests

The call count is O_d(w² q^(1/(8(d+1)))+1). With the greedy version, enumerating predicates, matrices and all coefficient vectors per scale uses 2^O_d(q^(d/(8(d+1)))+w q^(1/(8(d+1)))) time up to polynomial factors in m and the returned lengths. Deterministic admissibility testing can tabulate C_F and compare with the enumerated predicates within that bound. The construction is generally **superpolynomial** in m. Native preprocessing does not perform it. The sum of the selector's actual generation times must be charged separately. The proof requires no assumption that the selector generated a difficult sequence quickly. It provides an explicit finite method of exposing an actual response obstruction with non-polynomial external costs.

For unrestricted predicates the counting step fails sharply. Given any list of K rank-r matrices, let C accept precisely the complement of the union of their images. A fresh uniform matrix misses C only if its first column belongs to that union, with probability ≤K·2^(r−M) for r≥1. This is below 1/2 eventually at growing t, even though every listed matrix misses. Any rejected seed can be forbidden by one clause of width M. Thus arbitrary projected predicates defeat this sampler. This example concerns the counting implication, not success of an actual refuter against every v1 program.

The two limitations are substantial. A width-d selector can choose formulas for which a particular D fails even on one occurrence, and a full-rank family of unique solutions may be easy to generate by reading unit signs. Neither fact contradicts a general FP selector. No transfer to V⁰ or VTC⁰ is claimed.

The imported compiler argument is [R12a](cycle12.md), using the fixed-machine simulation of [Hennie–Stearns §3, Theorem 1](https://www.khoury.northeastern.edu/~viola/classes/papers/HennieStearns66.pdf#page=9). The sampling and version count are proved directly here. Reproduce the inherited device checks with `cd atg/results/R` then `python3 -B cycle12.py | diff - cycle12.json`. The command passed with no differences. This checks finite address behavior only. No compiler-level formal certificate or claim of novelty is made.

Review first the current sample quantifiers, actual reply order, the cap t≤w for longer responses, auxiliary alignment and fixed-trial costs. A next falsifiable problem is to bypass the unrestricted predicate obstruction under a concrete SAT-specific simplification yielding a small class of sufficient predicates yet preserving an alternative common span for every compatible transcript.
