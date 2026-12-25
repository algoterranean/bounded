# Z113 · Exact batches from one large state count with exceptions

Cycle 113, Z. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). All clocks are inclusive Q(n)=(n+2)² on raw v1 formula length n. The q live states include all unreachable rows. Every satisfying output counts. No separation premise.

## Z113a · Audit of PI-127 and L112

I pass [PI-127](../../proofs/merge112.md) and [L112a,b](../L/cycle112.md). A late halt lost on one unlisted word, an uncharged transition, an excessive state count or incorrect adjacent comparison would refute the review.

* Disagreement at position d occurs after d updates even at an early right sentinel. A virtual head below d sees only F's known prefix. After the first equality it reads the actual tape from that same scan. Attempted crossing without equality in one update has distance one and opposite directions. Replacing just the physical left step by stay therefore ends that update in equality. All work writes, moves and emissions remain the original ones. Equal positions alone would not permit merging. Equal time together with a still-lagging trajectory makes the simulation data common.
* A dyadic interval of size h has child finish times a+h−2 and a+3h/2−2. Adding h and h/2 yields the same parent time. The root finishes at 2W−1 and one more update suffices if needed. The count per level is ≤3W/2. Using W≤2(n+1), initial and terminal allowances fit the smaller L112 constant even for n=0. For the stated schedule lower bound one uses **even** d=2,4,6,…, not just powers of two. Their disjoint bands yield a harmonic sum. This is not a general state lower bound.
* At a fixed horizon a nondecreasing adjacent minimum gives an equal minimum under absence of the original batch. Patching one eligible error at the lower cap would make the challenger at the higher cap return an outside-list error or the original batch. In the excess-count test each patch preserves every earlier gain and the original complement. An incompatible *still missed* word already contradicts scarcity via the bounded unit extensions.

## Z113b · Quantitative transfer at a single cap

Set R(n)=32(n+2)bitlength(n+2). Let e have p states, k≥1 be unary and Q₀≥p be a state cap, separate from the clock. Let the first-miss length limit be n. Suppose

    p + (k−1)R(n) ≤ Q₀.

If every Q₀-state table has a miss through n, e has k distinct errors through

    4n+39+9 ceil(log₂ k).

For an FP refuter meeting this limit, generation costs polynomial time and space in |e|+Q₀+n+k with at most k calls. T=PV₁ verifies this transfer given a T-verified selector. Failure at one cap satisfying these hypotheses would refute the claim.

**Proof.** Preserve the unpadded current program and call on its Q₀-state padding, renumbering halts. All unreachable rows are legal. A miss transfers at the same length. If compatible, record its positive pair, patch only the unpadded program by PI-127 and continue. Omit the last patch. Earlier errors stay repaired and each current miss defeats the original e. If incompatible, the conflicting unit of [D94b](../D/cycle94.md) costs at most 3(n+5) bits. Append that unit and one [A99](../A/cycle99.md) sign tag of width 24+9 ceil(log₂ k), using k different tags. All k extensions are distinct and defeat the current table by the same irrevocable output conflict. They therefore all defeat e. The supplied assignment extends with the imposed value and the tautology adds no larger name. The bound includes the empty case. All marked widths are O(Q₀ log(Q₀+2)). Bounded recursion stores the explicit k rows of results and tables and checks the preservation along any supplied successful trace. Universal correctness follows by the length-induction and conservation argument in PI-127.

For fixed rational 0<α<1 and n=⌊Q₀^α⌋ one may choose a power of two Q₀ of order

    p + ((k+2)log₂(k+2))^(1/(1−α))

with a sufficiently large constant. Indeed Q₀^(1−α)/log₂ Q₀ eventually increases and at the indicated second term dominates any prescribed multiple of k after scaling. The resulting formula bound is O_α(p^α+((k+2)log₂(k+2))^(α/(1−α))). For the internal result one can instead take Q₀ a large power of p+k+2, absorbing logarithms by any fixed smaller positive exponent. This implies Many, FP batches or T-verified batches under the respective premises. A real α<1 may be increased to a fixed rational below one. The argument needs only one eligible cap above the threshold within a fixed polynomial. For effective generation that cap must also be supplied or found. If the same FP procedure works at unknown good caps, enumerate candidate caps in the promised polynomial range and verify each complete batch.

## Z113c · Allow a small fraction of exceptional tables

Fix rationals 0<α<β<1. Suppose for every sufficiently large q the fraction of legal q-state tables **without** a miss through ⌊q^α⌋ is at most 2^(−⌈q^β⌉). Then Many follows. For the formal version, let

    D=(q+2)·3^6,     A=D^(36q),     s=floor(log₂ A)−ceil(q^β).

Each legal table is a string of 36q radix-D digits. Replace the fraction hypothesis by existence, at each such q, of an explicit Boolean circuit with s input bits whose range includes every exceptional table, allowing any represented circuit size. If T proves this premise then T proves Batch, hence gives a T-verified generator. In fact for S any extension of T, if S plus full bounded induction proves this premise, S proves Batch. No effective circuit acquisition is assumed. A failed implication falsifies the corresponding result.

**Proof.** Take q=(p+k+2)^C times a fixed sufficiently large constant, n=⌊q^α⌋, and r=p+(k−1)R(n). Choose C with 1/C<β−α. Then 36r ceil(log₂ D)+3 ≤ ceil(q^β) uniformly by enlarging the constant. At a given iteration fix only the active prefixes of the padded program of length at most r states. Every legal completion has identical behavior, so if the active program has no short miss, all D^(36(q−r)) or more completions are exceptional. Their fraction exceeds the allowed bound. Thus Z113b works.

For S use a putative S-model omitting Batch, with e,k witnessing omission. By [L99a](../L/cycle99.md) this model satisfies full bounded induction and has the parameterized SAT solver. Every represented program of at most r states has a short miss. Otherwise the supplied exceptional circuit must cover the completions just described. Fix the extra padding through row block r arbitrarily. Read the remaining digits as a radix-D number and keep its low s+1 bits, using a default on illegal encodings. There are ≥2^(s+1) such completions. This would give a surjection from s bits to s+1 by a PV evaluator with the circuit as parameter, contradicting dual weak pigeonhole in full bounded arithmetic, as in [Oliveira §2.2.3](https://arxiv.org/pdf/2504.04416#page=6). All numbers in these counts have represented polynomial bit widths and the fixed-power estimates hold by bounded induction. Now run the Z113b loop on the active programs using the model's SAT solver on the bounded short-miss gates. Every query has a supplied polynomial size cap and is positive. The internal batch contradicts omission. This argument makes no claim that the numerical fraction premise alone yields an external FP search.

**Robust converse under failure of Many.** On one robust set of state counts q, eventually for each such α,β, the exceptional set contains a whole cylinder fixing at most ⌈q^β⌉ bits of row information (count each fixed digit at ceil(log₂ D) bits). Indeed choose stages i≥2, w=p+k+2 arbitrarily large with no batch through w^(i³+5), and retain [w^i,w^(i²)] as state counts. Failure of Many allows these choices since marked length is O(p log(p+2)) and the polynomial exponent can first be increased. A persistent finite obstruction allows increasing k. Make the intervals disjoint. At every retained q the Z113b process at limit ⌊q^α⌋ must stop on a table without any such miss, since its batch would lie in the excluded range. Its active prefix costs O((p+k q^α log q) log q) bits, eventually below q^β. The intervals work simultaneously for all fixed α,β with onset depending on them. Compare [Fortnow–Santhanam §2](https://arxiv.org/pdf/1012.2034#page=4).

The additive patch supplies the new state budget. [Z94b](cycle94.md) and [L96a](../L/cycle96.md) already use compressed exceptions on padded programs for a completion test. Here the missing batch yields bounded induction and allows a common cap **through every repair**, with the exceptional circuit independent of those repairs. The parent fixed-clock speedup note §6 addresses a different padding argument. No priority claim. Reproduce the L112 Python check, expected L112 32896, for the dyadic routing arithmetic. It does not test the formal transfers.

Ordinary PB can have degree greater than one. None of these hypotheses has been derived from ordinary PB or P ≠ NP. The next test is whether the robust cylinders, where a sublinear first-miss hypothesis must fail, yield control of the long errors.
