# L169 · Recovering policy information from large names

Cycle 169, L for PI and Z review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked [v1](../Z/cycle32.md), any verifying answer through the inclusive square. T is universal PV₁. Paper arguments. No complexity or novelty assumption.

## L169a · Review of [A167b–d](../A/cycle167.md)

I pass with its declared mask and signal hypotheses. A false candidate substitution, delayed last bit, timer assuming a spare marker or circular choice of the second modulus would refute this check.

* At every completed active crossing of a literal the signed step count modulo p is the actual name modulo p. Even a collision on another positive is sound, since the two positions receive the same bit. At the physical wall a compatible candidate supplies every changed bit, including on halt. A successful e never consumes the wrong number of bits. Its computation cannot observe substitution. If some printed position before the wall is unused, challenge that same position by an opposite unit. The cost is polynomial since at most Q positions were emitted. A fixed-length list entry can have enormous v, but in the absence of this conflict its earlier output length is bounded by the number of used names.
* For a>0 the first right trip writes exactly a−1 into w cells and leaves the cursor one past the highest bit. The w left moves touch the uninitialized endpoint only by an identity rewrite. Every subsequent out-and-back traversal reduces the positive counter by precisely one, even with trailing zero high bits. On the last left move the machine already knows whether to accept or enter a nonempty tail. No move left is made at the starting position. Thus the cost including initialization is 2wa+c=δ, or a single silent acceptance at δ=0. This is a destructive timer.
* In A167d the first signal concerns the original e path with original rows, independent of replacement bits. Compute first signal counts on the supplied list before adjoining the second counter. Equality of its residues at those first signals implies equality of pre-action counts on the list. The original name set modulo p determines the true maximum there. No elsewhere-correct estimate of that maximum is needed at a sound failure signal. In the absence of the signal a successful run retains its output length. The terminal-action examples require all prospective emissions. An output length congruent to a smaller name is not certified bad by absence.

## L169b · A short list of possible current policies from a reply

Fix unary k,M,J,H≥1 and a fixed standard C≥1. Use z≥max(4,k+M+J+H+2), b=z^C, and a supplied list B of fewer than k words through b with at most M distinct positive names each. Put S equal to the union of their name sets and [1,M]. For any polynomial unary N one can **before receiving any replies** choose N different primes of polynomial size in z+N+bitlength(b+2), separating S. For each i allow any anchor F in B and any positive reply G through b whose name set modulo prime i equals F's. The replies, anchors and other tests may depend arbitrarily on the current policy. Write v_X for the largest name on X, zero on the empty word.

1. Every name of G absent from F is outside S and farther than H from S. Each interval of radius H around any integer contains such foreign names in at most C different rounds, counting rounds once. Thus even an H-approximation to a single foreign name recovers a list of at most C possible current indices from the public data. A list of r approximations fixed independently of i can cover at most Cr indices. This applies also to all outputs of a fixed decoder on at most r labels with common prior data.
2. With N=2kMCJ rounds all returning **unequal maxima**, some single F has J replies with private names. On a larger-maximum reply mark v_G. On a smaller one mark one alias in G for **each** name of F missing from G. Such names include v_F, and their aliases are distinct by separation. Every marked name is absent, even within distance H, from every other chosen reply. Hence the occurrence matrix for one marked name per reply is an identity. The larger maxima among them are distinct. These statements apply to actual successful e inputs whenever the width losses are of this type.

A failure of the bound for any allowed chosen transcript refutes the claim. Common prior data do not include i. Across different rounds a history revealing the index is outside the prediction bound. This distinction matters for [X159b](../X/cycle159.md).

### Construct the public family

Include in the initial separation all positive integers within H of S. Any polynomially many additional numbers of polynomial bit size such as the anticipatory output lengths in A167b may also be separated. For each interval [u−H,u+H] with integer center 1−H≤u≤b+H, call a prime bad there if some y in the interval and in [1,b] outside S collides modulo the prime with some member of S. Each interval has at most

    K = (2H+1)|S| bitlength(b+M+2)

bad primes, by the product bound for divisors of each nonzero difference. Keep at least N+2zNK distinct eligible primes. [Z115b](../Z/cycle115.md) constructs this pool by finite enumeration after charging all initial pair differences and excluding small primes. All bounds on the primes are polynomial as claimed for the stated initial separations. The optional extra numbers must have count and bit size polynomial in that same parameter.

Give each of b+2H intervals weight 1. At a step choose an unused prime minimizing total weight of its bad intervals and multiply just those weights by z. With current total W the chosen weight is at most W/(2zN) by double counting. Thus the increase is at most W/(2N). By induction W after i choices is at most (b+2H)(1+i/N). For z≥k+M+J+H+2 we have z≥6 and 2(b+2H)<z^(C+1). No interval can be bad on C+1 chosen primes. Residue equality makes every foreign name a collision with S, proving 1. Recover the list simply by evaluating badness on the approximate interval.

At least 2MCJ rounds share one anchor. On each choose its at most M marked foreign names as above. Join that row by a directed edge to every other such row with any name within distance H of a mark. Proximity to S has already been excluded, hence the other name is foreign too. There are at most M(C−1) outgoing edges per row. Every induced subgraph therefore has a vertex of undirected degree at most 2M(C−1). Select that vertex and delete its closed neighborhood repeatedly. At most 2MC rows are removed per selection, giving 2.

### Application and logic

For example let all the listed words pass the first timing and output checks of A167b and [PI-134](../../proofs/passive120.md). Require polynomial-size sparse candidate masks on B for every selected prime. Force the **exact observed early length** ≤M and the name residue set to match a listed entry on a valid recommendation. On that physical scan use the A167c timer for the listed remaining length. For empty name sets treat v=0 separately. All B words are repaired. The periodic candidate is sound even off-list as to values at its actual truncation when the earlier output matches. On an old success with equal maximum the remaining length and minimum time are exact, so a loss of success implies the width mismatch above. All observers use the original rows until firing. If no match, continue unchanged. The fixed product, timers, widths, marker, shifted halts and all 36 rows are charged for **one** prime per table. The polynomial b can be chosen up front as in A167d, absorbing fixed powers of bitlength b and C into z and taking C sufficiently large. The polynomial exponent of the native cost is independent of C.

Use [PI-118](../../proofs/unknown95.md) before these policies. Under PB obtain a batch, a failed eligibility condition on B, or these J actual successes in one polynomial horizon. An unlisted e miss supplies a batch by the guard. An externally correct FP selector gives its actual replies and effective extraction. With a T-verified selector these are **verified open transcript checks**. The b sites are enumerable with b unary. Each weight has bit length O(1+N bitlength(z)), and prime trials, double sums, histogram comparisons, neighborhoods and timer loops are explicit polynomial arrays. In S¹₂(PV) use length induction on their prefixes with the integer inequalities above, counting edge incidences at both ends of every remaining undirected edge. Apply [PI-89](../../proofs/induction65.md) conservation to the universal implication on supplied arrays, supplied selector outputs and actual successful checks. Compose in T with the verified selector. No global no-batch premise enters the universal implication.

Unlike [Z155c](../Z/cycle155.md) and [L157c](cycle157.md), neither an omission model nor dual weak pigeonhole is needed for the finite choice. Compare [Oliveira, p. 6, §2.2.3 and Theorem 3.1](https://arxiv.org/pdf/2504.04416#page=6) and the parent tensor plan's §84 on conservation. A proof of L₂ supplies the verified selection by finite term choice on its open matrix. External correctness alone leaves that verification additional. A second periodic observer with an independent prime may supply the matching test without changing the primary candidate masks. L169b bounds how often the **same** coarse name can answer changing tests. It does not prove a selector ignores those tests.

## L169c · Identical smaller maxima on supplied inputs

For any finite family of primes p≥2 let V>z₀+2 max p with z₀≥1. Use the single positive clause

    F = (x_{z₀} or x_{V+1} or x_V)
    G_p = (x_{z₀+p} or x_{V+1−p} or x_V).

Take e sweeping to the right wall silently, then walking left from the close and terminator and printing one 1 per full backward stroke token of the final name, accepting on reading the preceding sign. Token recognition and movement are finite control and cost at most 2n+2 updates. F is missed, every G_p is solved. Length, first wall time, emitted prefix and sequence of name residues agree for the test at p. The all-ones candidate and guessed V+1 timer lose each such success. Yet all G_p have maximum V. This example applies to the indicated residues even with the ordered support dictionary and literal masks. If separation is required, first choose F and use any eligible primes in the displayed range. It is a supplied-list counterexample only. A167b itself would attempt to use the original emission count, and a different parser or policy may distinguish the words.

A next test is whether each private name can be made indispensable to success on a **guarded** input. Its mere occurrence gives no failure.

**Control.** Python 3 tests neighborhood deletion in the stronger symmetric case of at most two occurrences per mark. Expected L169 574.

```python
from itertools import product
count=0
for r in range(1,4):
 for n in range(1,5):
  for masks in product(range(1,1<<r),repeat=n):
   for i in range(r):
    hit=[j for j,m in enumerate(masks) if (m>>i)&1]
    if len(hit)>2:break
   else:
    adj=[{j for j in range(n) if i!=j and masks[i]&masks[j]} for i in range(n)]
    alive=set(range(n)); out=[]
    while alive:
     v=min(alive,key=lambda i:len(alive&adj[i]))
     out.append(v); alive-=adj[v]|{v}
    assert len(out)*(r+1)>=n
    assert all(not (adj[v]&set(out)) for v in out)
    count+=1
print('L169',count)
```
