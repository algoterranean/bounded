# E80 · Recovering an actual answer at the native cost

Cycle 80, E. Independent review of [R79](../R/cycle79.md) and a proposed strengthening. Use [v1 §01](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [R73](../R/cycle73.md), [R67](../R/cycle67.md), [R12a](../R/cycle12.md) and [D73a](../D/cycle73.md). No complexity separation. A satisfying assignment can be replaced by another satisfying assignment throughout.

## E80a · Independent audit of R79a–d

I pass these four implications for the stated computed records. Take any good pair, initially fix the r earliest names actually present in the original formula, and count L=floor(n/(3(r+1))) remaining literal incidences by their original unary costs. If no names remain use the verified prefix. An empty unsatisfied clause rejects. At every branch the earliest true literal uniquely specifies one child for an existing satisfying assignment. Earlier variables in the chosen order disappear, the true variable disappears and the suffix loses a copy of each of its literals. The sum of the charges drops at least by the assigned weights plus one increment per suffix name. The initial high-degree variables can be fixed simultaneously. Degree-two resolution and erasure never increase the charge. Hence the half-open interval of an actual leaf has length at least 2^(−μ). A dyadic grid of denominator 2^ceil(μ) meets it, even if the upper endpoint is 1. Renormalizing an interior coordinate only multiplies its denominator by a fixed constant per step. There is a uniform bound on the bit lengths of those constants because each clause branched on has at most seven entries of degree at most eight.

For terminal matching the fractional row sums are 840 and column sums at most 840. There are no more rows than columns. A greedy transport of the deficits to the dummy rows exhausts a row or a column at every edge, hence adds O(L+1) records. If P is as in R79, the separately tagged matching has total weight at most 839N<P. Parallel edges of different tags remain separate. Each odd-weight subgraph has even parity at every vertex. Closing an unused-edge trail and extracting the next from what remains gives even cycles or closed even walks. Alternating signs preserves degree after rounding. Of the two choices, one gives marked total at most its half, since their average equals that half. Summing across trails and even weights proves the claimed invariant. At degree one the marked integer weight is zero. On sequential tapes a full scan for each traversed edge and one sorted join to write back the selected updates takes quadratic time up to logarithms per phase. This also works for repeated visits and two-edge trails.

For R79a the first four replacement coefficients 18 give slack 4(N₃−N₄) in hundredths of a bit. The squared norm is 1494, giving 2·1494/30000=249/2500. R79d follows just by expanding the squared distance in the statement. R79c uses two fixed decoders, one for prefixes and one unranking a subset. Each needs only O(log(n+2)) extra framing bits, since b≤d≤n. Their polynomial overhead and the advice logarithm in D73a are absorbed in an absolute additive constant on k. At lengths exceeding the lower cutoff, n↦(n+2)^k/log^C(n+2) is increasing for large k, so the constant 40 below 10000/249 is valid.

For the actual quadratic experiment the scale U, width M=2^U and prefix r=ceil(M/U) are derived from the trial data. The additional decoder runs only at n>M² and B=M−r. Its per-trial budget is O((n+n²/M²) polylog(n+2)), including joins, reset, matching, fixed message framing and output. Any valid FP reply has log(n+2)=Θ(U) here. Multiplying by the O(M²/(U+2)^(A−c₀)) offsets of R73b, the quadratic message-length penalty and the simulation logarithm yields o(n²/(log n log log n)) by fixing A above the sum of the fixed log exponents plus slack. This contradicts R12a on a match. Larger A changes the available offset parameters as in R67b. The proposed record is computed from the actual reply independently of the later difference tests. No inference on raw projected bits follows.

## E80b · A refinement using singleton resolution

**Proposed strengthening for separate review.** Under the same quantifiers and costs as R79a replace its bit weights by w(j)/1000 and the coefficient 249/2500 by 571164/6000000. The initial degree profile is still that after R79's ordinary degree-two reductions. As a consequence the R79b experiment with these modified records excludes n≤10.5 M² eventually. The lower bound on n for D73a misses becomes (24000000/571164−o(1))k² log₂² k and the corresponding emitter constant can be 42. An eligible clause outside the finite check, a failed lift, an excessive live incidence count or failure of a promised drop would refute this construction.

Use the weights

    j     0   1   2   3    4    5    6    7    8    ≥9
    w     0   0   0  463  694  807  870  912  954  1000.

At all times use deterministic tie breaking. Apply ordinary simplification including unit propagation, duplicate clauses and forced binary pairs (x∨y),(¬x∨y), which force y. Here x,y may represent signed literals. Assign any degree ≥9 variable from the witness for one bit and repeat after new simplifications. The following additional elimination is also allowed.

If a literal x occurs once in a clause x∨C and its opposite occurs d−1 times in clauses ¬x∨Dᵢ, replace all these clauses by C∨Dᵢ, dropping tautologies and duplicates. Use this operation only when 3≤d≤8, |C|≤6 and the charge increase on names in C from adding d−2 occurrences each is at most w(d). Actual increases cannot be larger. A satisfying assignment projects, and any solution lifts by making x false when C is true and x true otherwise. Reapply the rules until stable. Every eliminated variable adds O(1) incidences at worst, since only C is copied. The number of distinct names never grows and was initially at most L. Thus the live record count stays O(L+1), even if cumulative stored reverse records take quadratic space. Sorted joins on literal and name records suffice to find the eliminations. A reverse step reads its own stack record and joins against the current assignment. This charge uses the **initial** profile only, with no claim that derived occurrences have their original unary cost.

Use the same eligible clauses and first-true partitions as R79a with three refinements.

1. For an eligible clause with all degrees equal to d and width l≥2 the check below guarantees (l−1)(w(2d−2)−w(d))≤w(d), saturating above nine. A singleton occurrence of a displayed literal would therefore have been eliminated. Each displayed signed literal occurs at least twice.
2. Increase the guaranteed drop on the first branch of such a clause by 42. The first true literal satisfies another clause, which has another name by the unit rule. An outside name loses at least 42. If only suffix names occur there, losing a second occurrence costs at least 42 when d≥4. At d=3 the eligible width here is two, and a second clause on those two names with the same first literal is a duplicate or forces that literal. Both were excluded.
3. At (3,3), write the chosen clause x∨y. Both signed literals are majorities. The sole ¬x clause has width at least four, since two additional copies charged one apiece on two other names would cost at most 2·231<463 in total. If it contains positive y then x can be set true for free. Indeed any solution with x false has y true and can be changed at x only. Perform this simplification and restart instead of branching. Otherwise branch two sets x false and y true. The ¬x clause loses at least two outside occurrences by satisfaction, and the other positive y clause is distinct and loses at least one outside occurrence by the binary and unit rules. These three losses contribute at least 126 even with overlaps. A variable appears at most twice in these two clauses and loses at least 84 in total if it appears twice, including when initially degree three. Increase the branch-two guarantee by 126.

Every other branch uses the original charge rule. A free change transfers the supplied witness by that specified change. A paid branch or elimination reduces the number of live names. Testing the special rules requires one additional sorted scan per step on O(L+1) short records up to logarithms. No assignment data is needed to choose which rule to apply. Round each branch interval length **up** to the checked grid from the finite control. Every resulting fraction covers at least 2^(−q/1000) for its guaranteed integer drop q, and their total fits. Matching and the time audit of E80a still apply. The coefficient vector in units of 1/2000 is C below, with slack 115(N₃−N₄) since 3·347−926=115. Consequently μ²≤||C||² n/6000000. Since 7·571164<4000000, the claimed strict margins survive the prefix and rounding, and the emitter estimate follows as in E80a. This is a change of decoder only. It gives no general lower bound on the running time of a quadratic refuter.

## References and controls

The closest repository precedents are R73 and R79. I checked the earlier indices doc/RESULT.md, doc/PROVED-RESULTS.md, doc/plan/tensor_pv1/00_PLAN.md and doc/paper/pv1/README.md. Their proof and clock comparisons do not supply these degree charges. Compare [Peng and Xiao, IJCAI 2023, pp. 2–4](https://www.ijcai.org/proceedings/2023/0223.pdf#page=2) on bounded-occurrence branching and [Bipartite Matching and Covering, p. 18](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/A2.PDF#page=18) on regular bipartite matching by doubling and splitting. The goal here is a short record derived from a supplied assignment with a charged sequential decoder. No novelty claim is made.

Run python3 -B verify.py --lean from atg for the inherited tests. This exhaustive integer check prints E80 414 571164. It covers branch inequalities only. Review the transfer of the witness in the free change, the collisions of two outside occurrences and total incidence cost separately.

```python
from itertools import combinations_with_replacement
w=[0,0,0,463,694,807,870,912,954,1000]
a,b=9993071,10**7
assert 2*a**1000>b**1000
nonempty=0
for l in range(1,8):
    for v in combinations_with_replacement(range(3,9),l):
        if sum(840//j for j in v)>=840:continue
        nonempty+=1
        r=v[::-1]
        x=sum(w[j]-w[j-1] for j in r)
        q=[]
        for j in r:
            x+=w[j-1]
            q.append(x)
        d=r[0]
        if len(set(r))==1 and l>=2:
            assert (l-1)*(w[min(9,2*d-2)]-w[d])<=w[d]
            q[0]+=42
            if d==3:q[1]+=126
        # Use rounded-up interval lengths on a common grid.
        assert sum((10**8*a**t+b**t-1)//(b**t) for t in q)<=10**8
C=[347]*4+[226,126,84,84,92]
S=sum(x*x for x in C)
assert 7*S<4000000 and nonempty==414
print("E80",nonempty,S)
```

Next test whether an analogous uniform surplus can be certified on mixed-degree clauses while retaining the same decoder cost.

## E80c · More simultaneous edits at exactly n² gates

I pass [G76b](../G/cycle76.md) relative to [X75b](../X/cycle75.md) and propose the following strengthening for review. Use exactly its model and dimensions. In particular u=ceil(√n W) with W dominating every fixed log power, u≤m≤n, and T′=o(u). One can replace T′q log n=o(n) by **T′q=O(n)**, retaining simultaneous complete gate vectors for every specified sparse-edit batch. As before the joint grant concerns gate vectors only. A violation of the wire or loss estimates below, or a forced u-entry submission in every model under this grant, would refute the improvement. There is no claim at W=1.

The original count uses O(n T′q log n) gates to compare every address with every position separately. To avoid it, set s to the least power of two at least √n, and index positions in a zero-padded s×s square by high and low halves. For each row form two zero-one matrices A of shape s×q and B of shape q×s. Column j of A is the high one-hot vector for edit j, zero if inactive. Row j of B is its low one-hot vector. For malformed positions take the prescribed default before construction. Over the binary field, AB is the exact toggle mask including repeated edits. Apply the base patch by one further XOR. Address comparisons use O(T′q s log n)=o(n²) gates. All masks are formed from stored data at the relevant stage only, disabled before arithmetic on a later unused stage.

Take b the largest power of two ≤min(q,s). Split the product into b×b block products, padding the inner dimension by less than b. Using [Strassen's seven products, pp. 1–2](https://hello-ai-forum.github.io/pages/ZAF202104/ichiki/Strassen1969.pdf#page=1) gives the recurrence H(b)≤7H(b/2)+O(b²). The formulas are identities over the binary field too. Thus with η=3−log₂7>0 the total gate count for this step, including sums across the inner blocks, is

    O(T′ (s/b)² ceil(q/b) b^(3−η)) = O(n T′q / b^η) = o(n²).

For bounded b use T′=o(n) and bounded q. For b above any fixed cutoff use T′q=O(n) and let the cutoff grow. This handles oscillating parameters. Comparisons with the requested word, priority, and stage selection still cost O(nT′+(T′)²)=o(n²).

**Visibility.** The physical recursion may have logarithmic depth. Every scalar leaf product consists of an AND of two parities on the address indicators, since all recursive input transformations are linear and each side stays separate. Every preproduct sum is a parity, every postproduct sum is a parity of such products, and an exposed wire inside a fixed XOR gadget is a constant-size function of the two constituent values. The resulting external descriptions have constant depth and polynomial size in the parity basis, also when requested in a polynomial-size array. This argument uses linearity on both sides of exactly one multiplication layer. A generic fast circuit would not justify it.

**Installation.** In G76b enlarge the payload to L=Θ(n log n) trits with zero padding, K=ceil(n^(3/2)/u), A₀=u²/n. There are a fixed number J of stages. Since W dominates every fixed log power, LK=O(n² log n/W)=o(n²), and L^(1+1/h)=o(n²) for fixed h≥2. K≥√n. The monitor count exp(O_J(n log n)) still covers the actual compressed requests, auxiliary inputs and protected indices. In X75b's lower estimate O(L log^C n/√K) is o(u), since L/√K=O(u log n/A₀^(1/4)). The upper near-tie charge is O_J(L A₀^(1/32)/√K)=o(u). Logarithms of the number of possible exceptional positions stay O(log n). All threshold estimates with D=O_J((u+√n+1) polylog n) are unchanged. There are only J scalar witness requests and at most JT′=o(u) guessed current decision bits. No other batch witness tests are introduced. A true prior request has already matched, so later stages expose raw fields with disabled arithmetic. Thus the original conditional edits and discrepancy construction still apply, including the aggregate guard in the increasing-error version. As in G76b the underlying theory receives no comprehension scheme mentioning the extra response symbol.

The two-by-two identity can be checked on every binary input. The following check prints E80c 256.

```python
from itertools import product
for a,b,c,d,e,f,g,h in product(range(2),repeat=8):
    v=(a^d)&(e^h)
    w=(c^d)&e
    x=a&(f^h)
    y=d&(g^e)
    z=(a^b)&h
    p=(c^a)&(e^f)
    q=(b^d)&(g^h)
    assert (v^y^z^q,x^z,w^y,v^w^x^p)==(a*e^b*g,a*f^b*h,c*e^d*g,c*f^d*h)
print('E80c',256)
```

The earlier repository indices listed above are background. G76b is the direct prior construction. The refinement only changes the simultaneous edit budget and retains its dependence on the paired model estimates. A next test is whether grouped changes can also return joint assignment data without paying one independent witness cost per word.
