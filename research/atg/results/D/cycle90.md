# D90 · Private deliveries and unequal child ranks

D, revision 1 for PI and E review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External mathematical arguments. No complexity hypothesis. The first model charges private deliveries on a fixed schedule with local data access free. The second charges the entire sequential computation on the actual ordinary v1 word, any answer, inclusive (n+2)² deadline. Neither conclusion transfers the first access convention to the second.

## D90a · Independent audit of [G88a,b](../G/cycle88.md)

I pass the two statements with their stated quantifiers over r≥1, C≥0 and unrestricted bijections fixed before the input. A wrong attainable count, failure of the bijective extension or a protocol beating either claimed upper bound would refute this audit.

Fix all tapes first. In [G85a](../G/cycle85.md) the views of 1 and 4 start with at most 2r bits jointly and recover the output triple on success. The mutual information of 2 and 3 starts at most r+d conditional on success and must reach at least 2r−d. Retained inbound payloads account for each increase even when a bit is computed from earlier receipts. Thus for each fixed split U,V′ the lower bound on d is itself a half integer. Rounding the common lower bound up to the next multiple of 1/2 agrees with the affine ceiling except at K=2r−C=3h+1 with r−C≤h. The latter condition is r≥2h+1. This step would require rechecking for adaptive free timing.

In that exception √(N/λ)=2^(h+v)√2. The rounded L therefore covers all shifts without wraparound collisions **between** classes at a fixed y-group. At a fixed z-group the index t is already known, leaving exactly 2^v possible shifts per class. The y endpoint needs both the local shift and t, giving 2^w choices. Site 4 knows both endpoints and identifies g from their difference, without knowing x. The two other endpoints know g directly. Site 1 uses its suffix and the same recovered g. The edge count L·2^w≤N and capacity λL²≤N make the partial assignment injective separately for each x. Matching the complements really gives a bijection. The certified fraction is λL³2^w/N²=ρ³2^(−h−1/2), even if some uncovered cells accidentally succeed. No charge for a free lookup table is included in C. Explicit enumeration of all N³ inputs and storage O(rN³) bits suffice.

At r=2h+1,C=h+1 any positive V′ leaves U≤h. The affine construction at d=h+1 has V′=0, so maximizing over this last split suffices. At each x, paired output classes cover at most min(N,ij) per i by j block. Replace each by its perimeter, allow unused units as parts of size one and split oversized parts at M. The differences of floor(j²/4) through M−1 are nondecreasing. Thus the fixed count of M parts leaves at most one positive remainder smaller than M−1 in an optimum. Odd perimeters balance in pairs even if one member is 1, giving a zero side. There are at most N positive-area blocks. Each y interval has length at most ceil √N≤N/2^h, so translates for a given z group never overlap. Empty sides require no guesses on successful cells. This realizes the relaxed bound without assuming the minimizing split or a separate bijection per observed input.

## D90b · Independent audit of [E88b,c](../E/cycle88.md)

I pass both claimed exponents in the specified [PI-112](../../proofs/residual87.md) tree for every fixed permitted ordering and δ>0 on all sufficiently large [R12a](../R/cycle12.md) tables, menus, payloads and actual verified misses. Negation gives a fixed ordering and δ with violations at unbounded q, subject to the stated polarity conditions for E88c.

The child masks can always be reconstructed by joining each retained chosen set to conflict rows. They need not be inferred from an arbitrary integer vector. Intersect both allowances on U_A, including repeated literals inside and outside. Restrict the left allowance to the right's selected signs to check compatibility. The representative substitutions in PI-112 preserve this operation when made in succession. Count coordinates need ordinary nonnegative sums, and reducing the matrix operations modulo a power of two greater than 2d preserves the final values after all common blocks are added. Reachability uses the separate per-square threshold of [R86a](../R/cycle86.md). The power b used in E88b is local to a join. Group products by b and recursion depth with node and block tags. There are only logarithmically many choices at the polynomial cap.

When ¬l lies outside, observing it blocked witnesses that a selected sign implies l. Transitivity propagates every conflict of l. When B is empty the only conflict of l is with ¬l itself. With both signs occurring widely, a missing exterior opposite charges that sign to a unique subtree at that level, so O(d) full comparisons of tables suffice there. Using d²=O(n), E88c's two extra terms are subquadratic at K≤n^(1/2−δ). In E88b the exponent of the dominant extra term is at most 3/2+(ω−1)(α−δ)=2−(ω−1)δ. The fixed emitter uses no message. The trie forces n→∞ and the remaining polylogarithms including replay fit the strict saving.

## D90c · A bound using both tests within one cut

Keep E88b's quantifiers. Write s=s_A, u=|U_A|, l=K_L, j=K_R for each binary join A. On a satisfiable input these ranks are positive. Let e_A count signs in S_A **lacking an exterior opposite** and having at least one exterior conflict. With ω=log₂7 put

    B_A = (d+1)s(l+j) + slj
          + e_A l j u / max(1,min(l,j,u))^(3−ω).

For every δ>0, eventually on every actual miss,

    Σ_A B_A > n^(2−δ).

In particular let t count wide literal occurrences whose opposite never occurs widely, counted with multiplicity after the quotient. If t≤n^((4−ω)/2) then K>n^(1/2−δ) eventually for every δ>0. Negation supplies fixed parameters and misses violating the indicated bound for unbounded q. This permits some globally one-sided signs even with B nonempty.

**Mixed signatures.** For each sign p in S_A store the allowed bit of ¬p if available, otherwise the E88b count for p, omitting identically zero counts. Suppose selections X,Y agree on the signature. Every p in X blocks its opposite if present, so some sign in Y implies p and hence blocks all of p's conflicts. In the other case the count on X is zero. Equality forces zero on Y as well, so again Y blocks all of p's conflicts. Thus Y blocks everything blocked by X. Reverse their roles. This proves exact equality of allowed sets, retaining the original rank over every field.

**Data movement and batching.** Rebuild full child allowances once per representative in O((d+1)s(l+j)) up to logarithms by sorted joins. This also finds zero conflict rows. Intersect the needed opposite bits, check compatibility and carry the union for O(slj) more. For each remaining count use E88b's product of sizes l by u and u by j. When u>0 choose the largest power of two z≤min(l,j,u). Pad each dimension up to a multiple of z, expanding by less than two in each dimension. There are O(lju/z³) square products of order z. Including block replication, diagonal restrictions and accumulation costs O(lju z^(ω−3)) per count up to logarithms by [R86a's sequential Strassen implementation](../R/cycle86.md). Creating the two operand lists costs at most this since z²≤z^ω. When u=0 no product is needed. All records carry node, sign, block and position tags. Group by z, form products as in D90b, sort partial sums by final address and scan. Assemble each signature with its union and deduplicate by comparison merges, using fixed record widths within a node and separate node groups. Rewinds charge the compared length to the emitted record. Leaf full masks cost O(n(d+1)) total up to logs. A bye just carries its representatives. No random access, advice, supplied schedule or uncharged recovery is needed.

Cap deduplicated sizes at n². The rank of a parent is at most lj≤B_A and leaf ranks are O(n), so a violation of the sum bound never aborts for large n. Including quotient, lift, verification, storage, resets and frame, one fixed emitter costs

    O((n^((1+ω)/2) + Σ_A B_A) polylog(n+2)).

R12a excludes a violation. At a level Σs=O(n), Σe_A≤t+2d by disjointness. The product cost per exceptional sign is O((d+1)K^(ω−1)) when K≤d+1. Indeed if the minimum is a child rank, use the other rank ≤K and u≤2d. If u is smallest, use K²u^(ω−2)≤K^ω. For arbitrary K replace d+1 by d+1+K. Thus for the stated t and K≤n^(1/2−δ) the exceptional term has exponent at most (4−ω)/2+1/2+(ω−1)(1/2−δ)=2−(ω−1)δ. The other terms obey E88c's estimates. This contradicts the sum bound with a sufficiently small positive exponent loss.

**Scope and next test.** The change from E88b,c is a per-sign combination and a rectangular blocking charge. No stronger multiplication result or priority is asserted. Test whether a different exterior sign can replace an absent opposite cheaply whenever every literal blocking it also blocks the original row's conflicts. Neither private delivery nor these rank requirements exclude an FP refuter or a bare proof.

## Checks

I reran both Cycle 88 Python blocks with the stated outputs. Run this independent Python 3.10+ block with `python3 -B` and assertions enabled. Expected lines `2 2`, `8 20`, `32 170`, `D90 34208`. The first control uses one distinguished probe for the first row and counts for the others. The second optimizes the two perimeter budgets separately. Neither checks an asymptotic conclusion.

```python
from itertools import product
from math import isqrt
count = 0
for mask in range(1<<12):
    rows = [(mask>>(4*i))&15 for i in range(3)]
    for j in range(4):
        # j is a candidate private opposite probe for row 0.
        if not (rows[0]>>j)&1: continue
        if any((v>>j)&1 and (rows[0]&~v) for v in rows): continue
        seen = {}
        for X in range(8):
            P = 15
            for i,R in enumerate(rows):
                if X>>i&1: P &= ~R
            sig = (P>>j&1, *( (P&r).bit_count() for r in rows[1:]))
            assert seen.setdefault(sig,P) == P
            count += 1
for n in (2,8,32):
    table = [[0]*(n+1) for _ in range(n+1)]
    for a,b in product(range(1,n+1), repeat=2):
        table[a][b] = max(min(n,i*j)+table[a-i][b-j]
                          for i in range(1,a+1) for j in range(1,b+1))
    print(n,table[n][n])
print("D90",count)
```
