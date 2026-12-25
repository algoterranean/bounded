# E53 · Two uses of modal trits and the physical cost of the compressed key

Cycle 53, E, revision 1. Independent audit of G's proposed density argument, [G51c](../G/cycle51.md), [L52b](../L/cycle52.md) and [X52](../X/cycle52.md). [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Original v1 syntax and ordered binary gates. No separation assumption or external correlation bound is needed for the argument below. The direct-product variant and cost improvement are offered for additional review.

## Statement

For each fixed rational ε>0 and each specified standard floor a, consider the following assertion. For every admissible n>a, every internally correct total v1 SAT decider of at most n^(1+ε) gates admits a joint string of its answer bits on every represented list of n raw n-bit words. Its negation asks for a single n, device and list such that every proposed answer string disagrees at some position. The full-evaluation version asks instead for a joint array of complete evaluation vectors. I obtain independence of both versions over the true universal nonuniform AC⁰[2] theory and the V⁰(2) reduct. The standard model satisfies both by ordinary concatenation. The following gives the countermodel, at one nonstandard length. There is no implication about an arbitrary internal threshold or cofinal solvers.

## E53a · Audit of the density bound

Let x consist of M independent blocks of K independent uniform trits. Use one-hot raw bits. Put S_i(x) equal to block i's sum modulo three and let the available payload be AS(x), with A a full-row-rank ternary matrix of row distance δM. Work over the four-element field with a primitive cube root ω. Characters χ_v(x)=ω^(v·x) are independent by orthogonality since three is invertible. Every degree-D polynomial in the raw bits is in the character span of weight ≤D because every one-coordinate indicator is a linear combination of the three local characters. Products add indices.

Assume K is a fixed positive power of n, M between n/polylog n and O(n), and D=n polylog n. Set g=floor(2D/(δM))+2. Take frequencies v with zero ahead of each rival symbol by ≥g in **each** block. Denote their character span by V. For uniform v in one block any two multiplicities are within g of each other with probability O((g+1)/√K). Indeed, condition on the number R of positions occupied by the two symbols. Except with probability O(1/K) by the variance bound, R≥K/3, and one multiplicity given R is Binomial(R,1/2) with maximum mass O(1/√R) by the central binomial estimate. By symmetry the good block probability is 1/3−o(1), at least 1/4 eventually. Thus dim V ≥ 3^(KM)4^(−M).

For a polynomial P of the stated degree with support B, multiplication by P on V has rank ≥ |B| dim V / 3^(KM). Take dim V independent evaluation rows on the full trit space. Every translate is still independent, since it only scales the character columns by nonzero factors. Some translate has at least the mean number of its rows inside B. There multiplication by P preserves independence.

The frequencies of PV project injectively modulo the annihilator of ker(AS). Indeed two frequencies are a,b from V plus respective changes of Hamming weight ≤D. If their difference is a nonzero lifted row word, then a shifted by that lifted word lies within 2D of b, choosing sign appropriately. In each of at least δM blocks that shift moves a zero lead to a rival lead. Restoring a zero lead requires at least g changes, since the signed difference of the two multiplicities must move by ≥2g and a change contributes ≤2. This contradicts δMg>2D. Hence restriction of PV to each payload fiber preserves rank, by character independence on the kernel. In particular for every payload y,

    Pr[P≠0 and AS=y] ≥ 4^(−M) Pr[P≠0].

The left side is absolute mass in the original product space. No extra division by the fiber size is required.

For an AC⁰[2] predicate H of fixed polynomial size and constant depth use independent random binary linear forms for each OR, complement for AND and exact parity. Taking O(log n) forms per OR makes the pointwise total failure ≤n^(−10) by a union over correct gate inputs. Form the product P of r=ceil(n log₂ n) independent approximations. The total degree is n polylog n. At H=1 its probability of retaining a one is ≥1−rn^(−10), at H=0 the probability of a false one is ≤n^(−10r). Averaging the preceding display gives

    Pr[H=1 and AS=y] ≥ 4^(−M)(1−rn^(−10)) Pr[H=1] − n^(−10r).

For every cell of mass ≥2^(−n log₂ n) the conditional probability of each y is ≥4^(−M)/2 eventually. This permits the resampling in G51c with one-step density cost at most 2·4^M. For the mixed-list proof one needs **M=o(n)**. The compressed key in E53c permits this while keeping M≥n/polylog n.

## E53b · Predicting the entire vector without invoking a correlation estimate

Let m=floor(n/2), B=ceil(n^(1/10)). Take a fresh independent uniform trit array z with m blocks of B trits, supplied in one-hot form. Let y_i be the trit sum of block i. For every polynomial-size constant-depth nonuniform AC⁰[2] vector C on all raw bits jointly, the probability of correctly predicting all m pairs ([y_i=1],[y_i=2]) is at most 3^(−m+o(m)). A constant output gives 3^(−m). This estimate concerns whole trits.

Approximate all 2m outputs jointly by degree-d binary polynomials with d=polylog n and pointwise joint correctness probability ≥1/2, using the same gate construction. Fix one realization and let T be its agreement set. On T, for either u=1 or u=2 the phase ω^(u y_i) equals

    1 + (ω^u−1) P_(i,1) + (ω^(2u)−1) P_(i,2).

For any frequency v choose a most frequent symbol u_i in each block, and subtract it across the block to obtain v′. Zero is now a modal symbol in every block. On T, χ_v equals χ_v′ times the product of the corresponding phases. The product has degree at most md in one-hot bits. Therefore **all** restrictions of characters to T are in the span of restrictions of frequencies within Hamming distance md of the set of blockwise zero-modal frequencies. The former space has dimension |T| since unrestricted characters span all functions. It remains to count the latter neighborhood.

Take t=floor(B^(1/4)). A uniform frequency block has zero within t of winning with probability ≤1/3+O((t+1)/√B) by the same near-tie estimate as E53a. Each block outside this event needs at least t/2 changes to make zero modal. At most floor(2md/t)=o(m) such blocks can occur in the neighborhood. The number of ways to choose these exceptional blocks is exp(o(m)) by the binomial entropy bound. Independence now gives

    |T| / 3^(mB) ≤ exp(o(m)) (1/3+o(1))^(m−o(m)) = 3^(−m+o(m)).

Averaging over the approximations and using the pointwise lower bound 1/2 proves the circuit assertion. This does not estimate signed correlation with a single output bit.

For related background see the [CslibFrontier Smolensky direct-product theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Smolensky/DirectProduct.html), specifically smolensky_phaseChar_direct_product on Boolean blocks. That statement uses a different block alphabet and gives an exponential bound. No priority claim is made and the estimate above is derived independently.

## E53c · Gate accounting below every superlinear power

In [X52b](../X/cycle52.md) choose J₀ a power of two in [c log₂ n,2c log₂ n] with fixed 0<c<min(ε/20,1/20). Use its syntax flag, table of exact short clause words, and dyadic long clause records from the first j-grid anchor per clause. The length remains O(n log log n/√log n). Short-word presence can be computed by comparing each pattern at every offset, for O(n8^J₀ J₀) gates including OR trees. This is o(n^(1+ε)).

Compute at every token the nearest opening on the left, nearest close on the right, and nearest nonstroke boundaries and sign for each run. Use interval doubling for prefixes and suffixes retaining the nearest marked item in each merged interval. This costs O(n log² n) gates with direct bounded interval tests for every wire. Compute stroke length and clause length by binary subtraction with ordinary carry tests. The flags for first j-anchor, clause scale and long-name grid entries of X52b then use a constant number of comparisons on O(log n) bits per record. Give arbitrary defined defaults on malformed inputs and force the final malformed key there.

For short-name signs within a long clause avoid comparing every eligible name against every token. Fix the clause scale j and a dyadic run scale k≤ceil(√j). For each multiple of k carrying a stroke and each i in [k,2k) through ceil(√j), test the length i, retaining its sign and opening ordinal. Such a run always has a k-grid stroke, and duplicates do not change signed presence. Only constantly many candidate j-anchors lie within 2j tokens of that stroke. Test active anchors there with the same opening ordinal and OR these sign contributions to the corresponding output field. Every contribution uses O(log n) gates. Summed over i there are O((n/k)k)=O(n) contributions at each (j,k). Thus O(n log³ n) gates suffice overall for these fields. Long-name fields use their predetermined grid addresses and direct tests. Every intermediate binary-tree gate in a presence OR is an OR on a fixed subset. All preprocessor wires have shallow synthesis. Witness expansion if desired can be avoided in the physical decider by projecting a decoded record in its external answer map, with the original exact-length expansion by shallow equality tests.

Let L be the decoded record length including activation, key, acceptance and X52b's compressed assignment. Pad it to at least n/log₂ n positions. Take M=Θ(L) via the tensor code of [G51a](../G/cycle51.md), using m₀=ceil(L^(1/h)) rows per axis and 4m₀ columns with h fixed sufficiently large, discarding surplus tensor rows. Then δ≥16^(−h), and O_h(M^(1+1/h)) gates suffice. Slot blocks of size K=ceil(n^η) with fixed 0<η<ε/3 need O(MK) ordinary binary gates for sums by balanced trit addition trees. Choose 1/h<ε/3. The masked wires, raw constants and final tests obey the same asymptotic gate bound. A fixed fragment with J slots still fits n^(1+ε). This charges gates, not rectangular serialization bits.

## E53d · Independent audit of list noncollection

Use the finite-fragment argument of [X52d](../X/cycle52.md) with these substitutions. For each block of z make two SAT rows for the two output indicators of E53b. Initialize state zero and advance a three-state running sum using the three one-hot input bits at each position, with a fixed number of binary gates per position. Pin all inputs by unit clauses with variable signs, and require the selected terminal bit. [PI-63](../../proofs/aggregation50.md) supplies a fixed rectangular encoding of O(B²) tokens before the last padding unit. Thus each row is a projection of z up to fixed padding and signs. At odd n add a dummy row with a fixed true formula.

Use the external discrepancy function of X52d. In a finite standard realization it compares a candidate with the actual list of truth bits, choosing the first mismatch if any. For fixed z this function is shallow. Each bank update protects the normalized raw queries and prefix guards by freezing all other banks and z. The current raw bank is disabled inside every earlier truncated reply, with its constant gates still exposed. At an enabled frozen bank the internal history is constant given its enable. The key preprocessor and every intermediate wire have the preceding shallow descriptions. Thus the cell predicate is shallow. Within every large cell the target record is fixed by its protected word, using a fixed standard choice of assignment for satisfiable words. The new physical values are selected by conditional resampling using E53a. Equal keys reuse the first match, because key equality preserves satisfying assignments and maximum name. Actual raw evaluation vectors are replayed rather than literally preserved.

With J fixed, the total mass discarded on small cells is at most

    J (2·4^M)^J 2^(O_J(n)−n log₂ n) = o(1).

At the end the density relative to the independent product of all banks and z is bounded by (2·4^M)^J=exp(o(n)). On the original product freeze all banks, guess every discrepancy index in the finite fragment and consider each candidate bitmap as a function of z. An off-promise oracle reply can be a shallow projection from any matching decoded slots with fixed defaults elsewhere. For each of at most (n+1)^O_fragment(1) guesses the candidate has a shallow realization. By E53b the original mass where any candidate agrees is ≤3^(−m+o(m)). The density factor leaves a vanishing upper bound. A surviving sample then gives every required witness of disagreement via its actual extra row query. [L52b](../L/cycle52.md)'s alternative using fresh index constants per syntactic term also works if previously selected disagreement bits and row calls are protected as specified. Neither implementation needs the true list of answers as an internal string.

Compactness and the generated hull give one nonstandard n with internal Point and no joint bitmap, so no joint full vector either. The universal nonuniform parity theory supplies the prefix parity recurrence and hence the indicated reduct. The proof uses external choice of the installed table for a fixed finite fragment. It supplies neither efficient sampling nor an upper construction after the general execution grant.

## Reproducibility and next test

Run python3 -B verify.py --lean from atg for inherited controls. The following small test checks the block distance inequality and the character index decomposition. It prints 3072. The asymptotic proofs are separate.

```python
from itertools import product
total=0
for B in range(1,5):
    for v in product(range(3),repeat=B):
        u=max(range(3),key=v.count)
        w=tuple((x-u)%3 for x in v)
        assert w.count(0)==max(map(w.count,range(3)))
        for t in product(range(3),repeat=B):
            if t.count(0)==max(map(t.count,range(3))):
                assert v.count(u)-v.count(0)<=2*sum(a!=b for a,b in zip(v,t))
                total+=1
print(total)
```

For the next falsification test, try satisfying the discrepancy obligations at a second cofinal scale. The density loss from a much larger changed bank can exceed the lower-scale event essential to this argument.
