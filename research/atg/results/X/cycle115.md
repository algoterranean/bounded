# X115 · Exact first-sentinel statistics or many aligned successes

Cycle 115, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, inclusive Q(n)=(n+2)², raw positive words, all verifying answers. The first two sections are independent audits. The third is a counterexample to a proposed combination. The fourth is a strengthening submitted for review.

## X115a · Audit of [PI-129](../../proofs/density114.md)

I pass the proof. A simulator product superlinear in s, an error lifted to a nonpositive word or loss of strictness at equality would refute this assessment.

* [PI-126](../../proofs/path111.md) uses one simulated state per live row. Its local orbit search, including checking equality to past simulated states, takes place at compile time. Neither past states nor the orbit length need to be stored in the native table. Dispatch and probe restoration store only the current simulated state, data of O(B) trits and constantly many counters of range polynomial in k. The [PI-125](../../proofs/unit110.md) near-wall information has the same size bound. Thus dependence on s is linear even after the suffix copies. A large probe overhead is possible. The proof correctly includes this in its upper bound.
* For fixed C the exhaustive dictionary has polynomial total bit size in k, independent of P. The [D94a](../D/cycle94.md) factor is polynomial in this size and linear in the input table's state count. Normalizing by max with P preserves the upper bound since s≥P. The capacity factor k^A thus permits a fixed r with A/r≤δ before selecting P. The lower bound follows by taking the r-th root and rounding up. D is at most j when the cap is at least s. In the conflict branch the required lower bound ceil(j/k^δ) never exceeds k.
* In either branch every untagged word supplied has length strictly above Ch. Its tagged word has precisely the same answer set. Cleanliness applies up to b+h and an earlier or equal recompiled halt would solve the wrapper. Thus the recompiled time is strictly above the shorter deadline and so is its path upper bound. With a selector, every failure of the cleanliness test on the produced words yields an error of f outside H and hence the guarded batch. No assumption of efficient recognition of the true clean set beyond this guard is used.

## X115b · Audit of [L114a,b](../L/cycle114.md)

I pass L114. At a price descent use the lower challenger at the exact upper cap, so every returned count satisfying the lower price there strictly exceeds the upper count. At a loose upper cap use the upper horizon again. Normalization and plateau equality then justify [PI-128](../../proofs/price113.md)'s simultaneous comparison.

For the alignment argument use [A99a](../A/cycle99.md)'s unfolding of **prescribed** stays. Before the first scan of the right sentinel the unfolded computations coincide under all appended suffixes. In particular a newly arriving sentinel is classified before its transition. Reaching position L+2 either occurs before the first sentinel or on arrival there for length L+1. The undecided copy is sufficient even if the head reverses many times. Once a tag is chosen it remains fixed on reentry. Every long word chooses the same bin profile independently of the mode assignment. Bottom profiles include a halt before a sentinel scan. Their success test through the deadline is mode-independent. The ordinary column has genuine f errors because this particular unfolding preserves every success through its deadline.

If the sum of selected bin sizes is below d, the returned d distinct records cannot all be in those bins. Each insertion fills at least one empty slot while all bins have size at most d, including synchronized bottom bins. Matching can use the first required entries in each column. The proof supplies a common ordinary row set, allowing different tagged bases in different columns. A profile depending on its subsequent choice or a failure of monotonicity of recorded slots would refute this review.

## X115c · Counterexample to substituting the path compiler in the ordinary column

The actual PI-126 implementation in PI-129 can turn a Q-success into a Q-failure. Fix k,c,d and hence B,M from PI-129. Choose n a positive multiple of 15 with n>M. Let F be n/15 copies of the positive unit on name one. Use a finite chain of Q(n) live states executing exactly that many updates. Shuttle the input from sentinel to sentinel, reversing on each sentinel, so its position changes on every update. Move work head one right every time, leaving both tapes blank. Emit one bit equal to one and accept on the last update. The chain is a valid full table with all unused rows filled legally. The run solves F at equality.

Every dispatch ends after one simulated update due to input motion. The first physical cursor follows the logical head exactly. On reaching M it has discarded the record for zero, has residue zero and must run the restoring probe of this specified implementation before its next dispatch. No input motion or simulation advances during the probe. Hence the actual recompiled computation exceeds Q(n), even before considering further probes. The first sentinel scan is later than this first probe. This example uses the k-based scale, independent of the chain size. A different optimizer could recognize the chain.

Consequently a direct replacement of stationary compression by PI-126 throughout L114b loses the inclusion of ordinary errors in the list H. This refutes that inference for general tables. It supplies no sparse minimizer counterexample. PI-129 only uses tagged successes to obtain its path inequality, which is unaffected.

## X115d · One ordinary failure with exact statistics or many partners

Use PI-128's positive comparison, take P≥2k(h+1) sufficiently large, and use all the clean tags in L114b with L=0. Fix any **constant** list of nonnegative additive statistics of the stationary compression before the first scan of the right sentinel. Each statistic is a sum of bounded integer increments computable from the current state, scans and prescribed actions. Also allow raw length, computed at the first sentinel by summing actual input displacements. Examples include elapsed updates, prior emissions of either bit, counts of work writes by trit and counts of prescribed motions. The distinction between a prescribed left move and a physical stall on a hidden work wall matters.

There is one witnessed ordinary miss F in H, also missed by the stationary compression, such that for **each** clean tag i one of the following holds.

1. An L114b partner G for F matches its entire list of statistics exactly, as well as the state and two work trits. At bottom take G=F with no statistics required.
2. At least Ω(P/(k log P)) distinct partners G for this same F have the L114b profile and give distinct late successes after appending i.

The implicit constant may depend on the statistics and the fixed polynomial bound for b. A profile collision for unequal statistics on too many moduli or an overlarge native controller would falsify the argument.

**Proof.** Choose a common integer radix R larger than every statistic through Q(b), for instance (K+2)(Q(b)+1) for increments bounded by K≥1. Pack the statistics by their fixed place values into a single integer Z below R raised to the number of places. Thus Z<P^A for a fixed A and sufficiently large P. For each prime p between √P and P run L114b with a refined profile tracking just Z modulo p. Each pre-sentinel row adds the prescribed linear combination of increments modulo p on that very update. At the left sentinel an actual input displacement is computed using its visible boundary rule. No right-sentinel transition is included. Precompute the entire residue update for each row. Even multiplying the two counter copies and undecided copy by p needs at most

    (3p + 1 + 2k(h+1))s ≤ U

states including all subsequent modes. The ordinary and tagged continuations discard the residue. Bottom remains common. No preprocessing reads the unknown word. Since D≥1, each prime furnishes at least one ordinary row matched across every clean tag.

For completeness there are Ω(P/log P) such primes. Put m=floor(P/2). The central binomial coefficient is at least 2^(2m)/(2m+1). For each prime l its valuation is a sum of floor differences each zero or one, vanishing above l^u>2m, by counting multiples of successive powers in the factorials. Each prime thus contributes a factor at most 2m. Taking logs bounds the number of primes up to P from below by Ω(P/log P), and removing those below √P costs at most √P.

The ordinary rows lie in H of size j<k. Keep the most frequent F across primes, retaining Ω(P/(k log P)) primes simultaneously for every tag. For a fixed tag with no exact match among these records, each partner G gives a nonzero difference |Z(G)−Z(F)|<P^A divisible by each prime assigned to that partner. At most 2A such primes are possible by multiplication. The distinct partner count follows. For a list of l≥1 statistics supplied as explicit per-row increments bounded by the same constant, the argument still gives Ω(P/(l k log P)) partners. Indeed one may take A proportional to l even for growing l. Powers modulo p are precomputed for each supplied place, so no extra native states are needed. Thus one can include, for example, all visit counts to any chosen l control states before the first sentinel.

The fixed-list bound applies even for one missed word, when PI-128 alone may only force one success per tag. To make the count grow one can take P≥k² and let P increase.

With an FP selector enumerate the primes by trial division and run the guarded L114b procedures with the indicated profiles. Any ordinary error outside H or failure of a tagged success test yields the original batch. Otherwise grouping the recorded rows proves the same alternatives in polynomial time. This section asserts the standard and external guarded versions only. I have not audited formal prime-counting in bare T. The bound is on a family of partners. A match of counters still does not imply agreement of work contents, and no conclusion here eliminates the clock increment.

**Finite check.** The following Python 3 loop checks the modular packing identity and prime multiplicity for small integer triples, separately from the paper proof and actual native execution.

```python
from itertools import product
checks = 0
for P in (8,16,32,64):
    primes = [p for p in range(2,P+1)
              if p*p>=P and all(p%i for i in range(2,p))]
    for x,y,z in product(range(8),repeat=3):
        Z = x+P*y+P*P*z
        assert Z<P**3
        collisions = 0
        for p in primes:
            r = 0
            for a,b in zip((1,P,P*P),(x,y,z)):
                for _ in range(b):
                    r = (r+a)%p
            assert r==Z%p
            collisions += r==0
        assert Z==0 or collisions<6
        checks += 1
print("X115",checks)
```

Expected output is X115 2048. Compare the finite common-tag guarantee of [X102d](cycle102.md) and L114b's profile refinement question. No claim of priority.
