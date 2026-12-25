# G67 · Predicting a list with adaptive SAT-search answers

Cycle 67. G, proposed proof for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex), [PI-71](../../proofs/parity53.md), [PI-76](../../proofs/compact55.md), [PI-83](../../proofs/collection61.md) and [X57b](../X/cycle57.md). No complexity hypothesis. The query interface below is external. It does not expose internal wires of a circuit implementing SAT.

## G67a · Weighted isolation for arbitrary external witnesses

Fix polynomial bounds on J≥1, size and auxiliary field widths and a constant depth. An adaptive caller makes J queries for SAT on ordinary v1 words of at most n bits. Its j-th query and output are each nonuniform AC⁰[2] circuits of the public data and explicit earlier replies. Runtime composition can have growing depth. The outputs here include the whole request, its length and validity guards, with deterministic defaults for bad interface arguments. An answer gives a decision and on acceptance a verifying assignment of the exact required length. Use true answers. At each new positive word choose uniformly among satisfying assignments on the occurring names and set gap bits to zero, or fill the gaps by independent fair bits. Repeated words reuse their whole answer. This has the same law as fixing one independent choice per word before seeing any data.

For any distribution of public x independent of the choices, and any event on x and the reply history, its probability is bounded by

    (16(s+1))^J times the maximum over decision guesses of
    E_hash Pr_x[event and the guessed history is uniquely isolated at each fresh positive],

where s=O(√n log(n+2)) bits per certificate. The inner event uses the **true** decisions and hashed assignments. The maximum can also include fixed auxiliary gap coins independent of x. A falsifier requires a test and event violating this inequality.

### Full response representation

Let g=ceil(√n). Use a rectangular certificate with the maximum index, presence flags and bits for names 1 through g, and one record at each regularly spaced g-th token position. If the grid position lies in the unary run of a literal with index i>g, record the active flag, i and its chosen bit. Otherwise zero the record. Every longer run contains such a position. Zero inactive values. Require equality at repeated indices. These fields are uniquely determined by the word and the chosen occurring-name bits. Even on the empty conjunction the maximum and all unused fields have fixed defaults.

If filling gaps, fix a string of n random bits per possible first occurrence j in the history. Include the first query index in the certificate, and use its frozen bits for names not present. The full answer reconstructs **without** needing the word. Read the maximum, use present small bits or any matching active records, fill gaps, and zero all positions beyond the maximum. Multiplexing each field, matching indices and picking first occurrences have constant depth and polynomial size. Reject replies are fixed. Include an explicit decision bit when necessary.

Test canonical encoding once the query is known. Enumerate positions, run endpoints and names by parallel bounded comparisons, and check token, literal, clause and maximum conditions. The grid occupancy tests use the given token positions and literal spans, without counting arbitrary subsets. Check repeated answers and freshness from earlier queries. Finally check the full assignment by the shallow v1 verification relation. This provides exactly one certificate for each allowed answer on a new positive word. The certificate width includes O(log(J+2)) bits for the first occurrence. Even with J polynomial, s has the stated order. For any fixed guesses of all certificates, all query and check computations are shallow in x because the guessed replies can be decoded separately and simultaneously.

### Weight calculation

Fix the auxiliary strings for gaps. Independently at each step choose d uniformly from 1 through s+1. Hash the s certificate bits by a uniform affine map to d binary bits and keep its zero bucket. Against K possible canonical witnesses, at d=ceil(log₂(2K)), any designated witness is the unique one kept with probability

    ≥ 2^(−d)(1−(K−1)2^(−d)) ≥ 1/(8K)

by pairwise independence. Use no hash condition for a rejection or a repeat. For one fixed true history this gives probability at least its original conditional weight divided by (8(s+1))^J. The factor 1/K appears exactly once at each new positive query, irrespective of later dependence. For fixed x the isolated true histories are mutually exclusive, since the first difference needs a different sole survivor on the same input. Sum and average. Summing over fixed decision vectors contributes the remaining factor 2^J in the displayed bound. We use no shallow test of unsatisfiability.

## G67b · A query lower bound at the square root and below

For each sufficiently large admissible n take 1≤u≤m≤n. There is a shallowly generated list of m n-bit v1 words on independent public fair bits x such that every caller in G67a succeeds in giving correct answers at u explicitly submitted distinct positions with probability at most

    2^(−u + O(J n^(1/4) log^C n)),

where C depends on the fixed size, depth and polynomial bounds only. Malformed submissions fail. Caller randomness independent of x and the oracle can be fixed and averaged. A falsifier would beat every such loss along unbounded sizes with fixed resources. In particular u=Θ(√n) requires Ω(n^(1/4)/log^C n) calls for constant success. This applies to callers required to work for every consistent correct SAT-search oracle. A helpful oracle deliberately encoding answers in witness choices is outside the conclusion.

Use PI-83 labels. Each is the XOR of b=ceil(log₂ n) majorities on disjoint odd blocks of independent bits of length ℓ=2p+1 of order √n/log^c n. Choose c large and fixed. Balanced pairwise counts with ripple additions and XORs cost O(bℓ log² n)=o(√n) gates. Tseitin clauses with unary names thus cost o(n) bits. Fix input by literal signs, require the output and pad to n by eight- and eleven-token tautologies. Each row is satisfiable exactly at label one. The caller can see x directly.

As in PI-76 patch unsubmitted positions by a member of a fixed family of O(m 2^(m−u)) bitmaps realizing all patterns on all m−u subsets. Independent uniform bitmaps suffice by a union bound over ≤3^m requirements. Each patched prediction is shallow on history and x. Bound perfect predictions on all m for any one patch.

### Amortizing a unique transcript check

Fix hashes and the guessed decisions in G67a. For each guessed transcript w of S=sJ bits use the shallow test T_w(x) for canonical verification, hashes and repeat consistency. On guessed rejection check the default without testing actual unsatisfiability. On a new guessed acceptance require a verifying certificate in the zero bucket. Let A be the set of x giving isolated true histories with these decisions and perfect patched predictions. For each x in A exactly one T_w is one. No competing w can first differ since the decisions are fixed and the successful fresh query reached has one survivor. Outside A no promise is needed.

Let P_{i,w} be the prediction with guessed replies. Use PI-69 pointwise probabilistic polynomials over F₂, with parity exact and OR approximated by testing independent random linear forms. With d=polylog n approximate each P_{i,w} at error ≤1/(8m), and each T_w at constant error ≤1/8. Repeat each T_w approximant O(S+1) times independently and use exact majority to reduce error below 2^(−S−4) by a binomial tail. The degree is D=O((S+1)d) by multilinear expansion. Denote the approximants by hats.

At each x in A all transcript checks and the m predictions for the true w are correct together with probability >1/2. Fix coins retaining at least half the points, giving A'. For every subset U simultaneously,

    Q_U = Σ_w T̂_w ∏_{i∈U} P̂_{i,w},     deg Q_U ≤ D + |U|d.

On A' this polynomial equals the product of the actual labels in U. We pay D only once per product. The exponential sum is an external dimension calculation, never an algorithmic cost assumed free in the caller.

### Grouped pivot argument

Use [X57b](../X/cycle57.md), based on [Chattopadhyay et al., §§3.3–3.5](https://arxiv.org/pdf/2609.28839v2#page=11). In each block take the basis of squarefree monomials x^V with |V|≤p, optionally multiplied by the majority h. The monomials are independent on the lower half cube by triangularity and on the upper half by complementation. Tensor over all blocks. Take B even of order √ℓ/log n. In each label bank mark a block high if a=|V|>p−B. The first other block is the pivot. Score a term by summing

    2 max(0,a−p+B) − B·1_high

over blocks, plus B/2 per occurring pivot majority. Multiplying by one raw bit increases score by at most two in every resulting term. Crossing into high pays the possible bonus change. At degree p, reexpansion in that block stays high without changing pivot or returns low and loses B before any bonus. This checks the key cost independently of how many bits the guessed history has.

Set t=ceil(8(D+1)/B), eventually with d<B/8. If at least t pivot factors occur, remove t. On A' replace each by its bank label plus all other majority factors of its bank. Expand, multiplying the nonpivot factors first and replacing the product of labels indexed by U by Q_U. Nonpivot factors preserve all monomial sets and pivot identities since h²=h. The cost of Q_U is at most 2(D+td), strictly below the removed tB/2. Therefore every term strictly decreases score. By induction the restrictions of terms with fewer than t pivot factors span all functions on A'.

The fraction of basis patterns lacking any pivot in a given bank is π≤(O(B/√ℓ))^b by the central binomial estimate. Thus mπ=o(1). A bank with no occurring pivot majority has basis fraction (1+π)/2. Allowing arbitrary exceptions on fewer than t banks gives

    Pr[A] ≤ 2 Pr[A'] ≤ 2^(−m+O(1+t log(n+2))).

This remains trivial if t>m. The patch cost and G67a give the claimed bound. For increasing tuples of r=o(u) errors the extra factor 2^(H₂(1/4)u+o(u)) of [PI-77](../../proofs/correction56.md) still leaves an exponential margin whenever the original loss is o(u).

## G67c · Additional unique transcripts and limitations

One may append S₀ extra bits for any replies with unique shallow verification given all guesses. The fixed pointwise uniqueness on A is essential. Complete ordered gate evaluation vectors with fixed-width padding and correct defaults qualify. The same proof replaces D by O((S₀+sJ+1)d). For arbitrary m≤n independent XOR-of-b-majority labels of block width ℓ polynomially growing in n, without SAT compilation, the loss in bits is

    O((J+1)log(n+2) + (1+(S₀+sJ+1)polylog(n)/√ℓ) log(n+2)).

This gives the stated square-root pivot scale on rows of n raw bits when ℓ is of order n/log n. A single majority per row does not have the tiny no-pivot fraction used here.

One independent choice per word works for finitely many callers by a union bound when the predicted probabilities vanish. A finite-fragment use can put the search symbols outside all old schemes. Standard correctness and represented outputs give the two implications for each ground query. There is no construction here of a represented SAT decision device exposing its entire evaluation. For such a device one must also charge the key equations and decoder wires. In particular the rank calculation did not remove the conditional cell loss in G62. This leaves the original unrestricted PI-83 endpoint open.

**Review and next test.** Check the transverse role of uniqueness on true isolated paths only, the canonical grid encoding, uniform gap coins, the single D per product and the independence of probe calls from unsupplied oracle data. Next seek a represented device whose gate-vector answers reduce to an additional unambiguous transcript of length o(n^(3/4)/polylog n) on the relevant histories.

**Reproduction.** Run python3 -B verify.py --lean from atg for inherited tests. This local check enumerates isolation counts, not the rank or asymptotic arguments. Output 36.

```python
from itertools import product
c=0
for s in (1,2):
    for k in range(1,1<<(1<<s)):
        pts=[x for x in range(1<<s) if k>>x&1]
        d=(2*len(pts)-1).bit_length()
        for v in pts:
            cnt=0
            for R in product(range(1<<(s+1)),repeat=d):
                a=[x for x in pts if all(((r&((1<<s)|x)).bit_count()%2)==0 for r in R)]
                cnt+=a==[v]
            assert 8*len(pts)*cnt >= (1<<(d*(s+1)))
            c+=1
print(c)
```
