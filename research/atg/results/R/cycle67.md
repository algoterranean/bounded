# R67 · Near-logarithmic rank at every active scale

Cycle 67, R. Proposed mathematical results for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex), [R12a](cycle12.md), [R40c](cycle40.md), [R44](cycle44.md), [R57a](cycle57.md), [R62](cycle62.md). No separation premise. All randomization is external. The selected formula and answer can change at every call.

## R67a · Short lists of offsets with a charged random payload

Let M=2^t and 1≤k≤t. There is a polynomial-time randomized construction of an M-bit offset list of size at most M 2^k poly(t+2), index length at most t+k+O(log(t+2)), using O(2^k(t+2)^5) stored bits. With probability at least 1−2^(−2t−5) its image under **every** binary linear map of rank at most k equals the full image of that map. Generation of one indexed offset on fixed multitapes from the copied payload takes O(M² poly(t+2)) steps. Conversely any set of offsets with that simultaneous guarantee has size at least

    2^(k−1) (M−k+2).

A counterexample would require a violation of one of these estimates or a smaller universal list. The lower bound concerns universal offset lists. An adaptive choice using the actual map has no such constraint.

**Compression.** Take h=t+2 ceil(log₂(k+1))+1. Identify an M-bit word z with a binary polynomial f_z of degree below M. In the field of 2^h elements consider the binary linear map

    D_α(z) = (f_z(α), f_z(α²), …, f_z(α^k)),

expanded to kh bits. For any binary subspace of dimension r≤k, some α preserves its dimension. The r=0 case is immediate. Choose a basis whose polynomials f_i have strictly increasing degrees by elimination. The determinant with entries f_i(X^j), 1≤i,j≤r, has a unique leading term from the identity permutation. Pairing larger degrees and larger j gives a strictly greater degree than any other permutation, by successive inversion swaps. The degree is below Mk² for k≥1. Thus some α makes the determinant nonzero. Independence over the extension implies the required binary independence. Compare the earlier rank-preserving families surveyed in [Forbes and Guruswami, §2, p. 7](https://www.ias.edu/sites/default/files/math/csdm/14-15/ForbesGur.pdf#page=7). The determinant argument here is self-contained.

**Stored portion.** Independently sample

    N = 2^k · (2k²h+2k+2t+10)

uniform kh-bit vectors g and use every offset D_αᵀg, over all α and sampled indices. For a given ordered independent k-tuple in the compressed space and desired k bits, the chance no g realizes those k dot products is at most exp(−N/2^k). There are at most 2^(k²h+k) choices. The union bound is below 2^(−2t−5). Smaller independent tuples extend to k-tuples. For each original map use a good α on its row space. Every consistent right side on the rows is a linear functional there, now realized by a sampled g. The same successful payload therefore handles maps chosen after the responder has seen every payload bit. No efficient universal test of a sampled payload is required.

The number of bits stored is Nkh=O(2^k(t+2)^5). Given an index, scan to the selected g, enumerate the field as in R40c by selecting the first monic irreducible, and compute the M dot products on monomials by repeated squaring. Enumerating candidates and trial factors costs O(2^(3h/2) poly(h)), within O(M² poly(t+2)). There is no field element order requirement. The external list can be scanned in polynomial time.

**Lower bound.** Fix k−1 independent linear coordinates. Inside every one of their 2^(k−1) fibers, the list must affinely span the fiber. Otherwise an additional independent linear coordinate can be chosen constant on the listed points of that fiber, omitting a possible syndrome. The empty-fiber case already fails. Each fiber has dimension M−k+1, proving the displayed bound. Thus logarithmic index length t+k+O(log(t+2)) is tight to additive O(log(t+2)). For an offset trial per message with fewer than M² choices this rules out k substantially larger than t, without any assertion about other decoding methods.

## R67b · Actual responder experiment

Fix d≥2 and C≥1 as in R57a and a rational 0<λ≤1. There are fixed large integers A,D and a uniform external randomized polynomial-time experiment with the following guarantee for **every** deterministic FP responder, all sufficiently large q and m the v1 length of a q-state table. With probability at least 1−2^(−m) the experiment obtains one of the following.

1. A miss, including invalid replies, or a refined overflow as below.
2. A nonzero square in X at fixed auxiliary settings on the actual named projections.
3. At some **active** scale t, a (k_t+1)-dimensional space of binary functionals on the first M_t named bits such that every nonzero combination has mixed differences in X_i and all d auxiliary blocks of weight >CM_t over i in block t. The pair of auxiliary settings per block is common to all combinations. Here

       M_t=2^t,     k_t=max(1, floor(λt)−A ceil(log₂(t+2))).

In particular taking λ=1 gives dimension t−O(log(t+2)), necessarily Ω(log log q) on every sufficiently large successful experiment giving outcome 3. The negation would require a fixed responder with probability above 2^(−m) of avoiding all outcomes at arbitrarily large q for the proposed experiment. The conclusion concerns observed projections on actual replies. It does not force the same selected formula or scale among calls.

**Active scales.** Keep w=floor(log₂ q) and U=w+floor(log₂ w)−b of R40 with b a sufficiently large constant. A witnessed failure has n>floor(w/4) by the short trie. Keep only

    t₀=ceil(log₂(floor(w/4)+1)/2) ≤ t ≤ U.

The lower cutoff tends to infinity. Fix any unused earlier private blocks to zero and omit their equations from Q and P. Each selected scale t=min(U,ceil(log₂(n)/2)) is retained. Thus all active stacked equations suffice. Without this adjustment the failed rank bound in R62 could have occurred at a fixed small scale. Projection V still takes the first M_U actual named bits in increasing name order with zero padding, as in R44.

**Native schedule.** Each active block has an independently sampled R67a payload. Use the R57a trial plus each indexed offset at the selected scale. Allow both ordinary named expansion and an extra fixed O(n polylog(n+2)) multitape decoder on F, the seed and s₀ extra bits. Write l=floor(log₂ n) and

    s₀ = max(0, l−t−k_t−D ceil(log₂(l+2))).

The decoder is chosen before the experiment. For example, it can fill the next s₀ named positions from those bits and then repeat the seed, expanding gaps after sorting. Declare overflow on a witnessed failure with more than M_U distinct names only if no such decoder message on the reported prefix gives a verifying answer. Exhausting these messages externally is polynomial. For t=U and n>M_U², the extra budget is at least floor(log₂(n/M_U²)) eventually on any fixed FP responder, since l=O(U) there and A>D+2. At λ<1 the budget additionally permits (1−λ)U−O(1) bits there. It remains logarithmic and does not cover arbitrary long tails.

Choose D to dominate all fixed polylog factors in the offset index overhead and the R12a accounting, then A>D+10. These constants enter integer calculations only and do not change the degree of the polynomial overheads. For every active t and sufficiently large q, l≥2t−2. As l−D ceil(log₂(l+2)) may drop at jumps, a uniform lower bound is l−D log₂(l+2)−D, eventually increasing. At l=2t−2 this suffices to make s₀'s internal expression nonnegative. The number of messages including the decoder flag is therefore

    2^s ≤ O(2^(t+k_t+s₀) poly(t+2)) ≤ O(n poly(l+2)/(l+2)^D).

The new stored bits per block are O(M_t), by R67a and the choice of A. Pack each block as one bit string rounded to the next device word. No separate field alignment per g is needed. The whole payload including X, auxiliary blocks and padding occupies O(2^U+w²) bits, fitting R12a for b large. Compute preceding aligned widths on the emitter, paying the R40c word costs O(M_t+w) plus polynomial in t+2 per scale, since each new length uses the displayed integer formulas. A fresh block scan suffices. Here w≤4n and M_t≤2√n. One emitter invocation takes T=O(n polylog(n+2)) with the new generator, original transposed product, sorting and emission. Consequently

    2^s (s+1)²(n+T)log₂(n+T+2) = o(n²/(log n log log n)).

Use R12a's interpreter, resets and verifier. A tried seed giving any accepted answer contradicts the verified failure, even if the answer differs from the responder's.

**Adaptive experiment.** At the start of each attempt sample the stored portions, then independently the auxiliary Y. Hold these stored bits fixed across that attempt. Reconstruct R62's B(Y) from the actual zero and unit payloads, also at each proper zeroed corner. Stop at any terminal outcome. Use Q=G diag(p(Y))+P B(Y), b′=PV(0,Y) with the active blocks only. Nullity increments now refer to the increasing filtration from t₀, beginning with zero. If all increments are at most k_t, extend a kernel basis one block at a time and search the local offset list to satisfy the new consistency constraints. The projections of the newly added vectors onto the current block are independent because any combination zero there lies in the preceding kernel. A failed scan makes this attempt inconclusive. Otherwise solve for X. Affine agreement there would match an actual tried seed at the selected scale. Walk the support of X to obtain the nonzero square precisely as in R62.

If an increment exceeds k_t, take k_t+1 new independent vectors modulo the preceding kernel. Every nonzero combination has highest block t. For each combination z use T=supp(z_t G_t). On T, nullity forces p(Y)=zP B(Y). With B* the sum of slopes on proper zeroed corners, zP B* is a sum of functions each omitting one auxiliary block. R57a's cube argument bounds the chance of at most CM_t disagreements with p(Y) there by exp(−(C+4)M_t), using the R57a distance (C+4)2^(2d+3) M_t. This is for fixed z conditional on stored bits, with terminal replies assigned default projections for the estimate. Union over fewer than 2^(2M_t) choices at highest block t and over t≥t₀ gives o(1). Thus simultaneously every such z gives >CM_t nonzero entries of zP(B+B*). In particular z↦zP is injective on the chosen span. Check all combinations explicitly, declaring inconclusive on failure.

The probability of some bad stored block is bounded by the summable tail from t₀ in R67a, also o(1). This estimate needs no independence between success of a payload and the responder's chosen map. Each independently resampled attempt therefore succeeds with probability at least 1/2 for large q. Use m attempts. All computations are polynomial at the fixed responder exponent, including separate scans, at most 2^(k_t+1) combinations per selected obstruction, O(m²) external calls and O(m²) random bits. Different attempts need not use the same stored portion. Each native code is deterministic and sees no responder slopes.

**Limits.** The two rank caps compare offset trials under the same native deadline. There is no deduction that unrestricted FP must have low joint rank. Nonlinearity, large joint rank and overflow still permit evasive responses. For the next test, seek a native construction charging offsets only against the actual kernel or using a different nonlinear correction. A claim that a smaller universal offset list could cover all k-syndromes must address the spanning lower bound.

**Review controls.** Review the first active scale, preselection of the random portion before Y, universality over the map after selection, missing-message branch, address packing and the logarithmic margins in s₀. Run python3 -B verify.py --lean from atg for inherited controls. This separate Python 3.10+ snippet checks two-row compression over the field of 16 elements and the exact size of a set meeting all affine codimension-two flats in dimension four. Expected and observed output was `R67 12 140 10`. These are finite tests only.

```python
from itertools import product, combinations
def mul(x,y):
    z=0
    for _ in range(4):
        if y&1: z ^= x
        y >>= 1
        x = (x<<1) ^ (19 if x&8 else 0)
    return z
def ev(p,x):
    v=0
    for j in reversed(range(4)):
        v=mul(v,x)^((p>>j)&1)
    return v
small=16
for p,q in combinations(range(1,16),2):
    off=sum(mul(ev(p,x),ev(q,mul(x,x)))!=mul(ev(q,x),ev(p,mul(x,x))) for x in range(16))
    assert off>0
    small=min(small,off)
flats=set()
for p,q in combinations(range(1,16),2):
    for v in range(16):
        flats.add(sum(1<<(v^u) for u in (0,p,q,p^q)))
least=min(x.bit_count() for x in range(1<<16) if all(x&f for f in flats))
print('R67',small,len(flats),least)
```
