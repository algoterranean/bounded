# R79 · Degree-sensitive recovery of an actual answer

Cycle 79, R. Proposed proofs for independent review. Use [v1](../../Geometry_and_Independence.tex) §01, [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [R73](cycle73.md), [R67](cycle67.md), [R12a](cycle12.md) and [D73a](../D/cycle73.md). No separation assumption. R79b uses the original quadratic deadline. R79c,d concern actual misses of D73a's fixed universal table with varying exponent.

## R79a · Encoding by the first true literal

For every verified v1 pair (F,a) on n raw input bits, fix the first r distinct occurring names in increasing order to their supplied bits, or all if fewer. The following polynomial-time encoder and fixed deterministic multitape decoder need at most

    r + ceil(μ) ≤ r + ceil(√(249n/2500))

bits to return **some** verifying assignment. Here μ is measured after substitution and deterministic simplification, before removing large degrees. Counterevidence would be a verified pair and r violating this size, output or cost guarantee. If fewer than r names occur, use their actual count and no extra data.

Run the [R73a](cycle73.md) reductions to stability. Remove tautologies and duplicate literals, fix pure names, eliminate opposite occurrences of any degree-two name by its single resolvent, saving reverse records. No other degree increases. An empty unsatisfied clause rejects a trial. The supplied answer projects to the smaller formula. Solutions lift by reversing the transformations, restoring disappeared names and final gaps by the same convention. Reapply these rules throughout.

Charge each remaining variable of degree j its weight w(j)/100, with

    j       0   1   2   3   4   5   6   7   8   ≥9
    w       0   0   0  50  72  83  89  93  96  100.

Their sum in bits is μ. First assign all variables of degree at least nine by the supplied bits, one bit each. A clause in the remainder is eligible for branching when the sum of the reciprocals of its variable degrees is strictly below one. Its width is at most seven. Choose the first eligible clause and sort its variables in nonincreasing degree order, breaking ties by name. For each branch i the preceding literals are false and literal i is true. Assign just these i variables. Each later variable loses at least its occurrence in this clause. Thus the drop in hundredths of a bit is at least

    q_i = Σ_{j≤i} w(d_j) + Σ_{j>i} [w(d_j)−w(d_j−1)]

for ordered degrees d_j. Use the branch of the first true literal in the supplied projected assignment. This preserves satisfiability. A clause on degrees (3,3) permits equal halves since both drops are at least 100. Otherwise allocate disjoint subintervals of relative lengths (993093/1000000)^q_i. The finite integer check below proves their total is at most one in **all** eligible cases, and each length exceeds 2^(−q_i/100). Reject when in unused space. Determinism makes all degrees and interval partitions available to the decoder on the same prefix.

Stop at no eligible clause. Every step assigning a large-degree variable costs a half interval. The total interval length is at least 2^(−μ) by telescoping. As in R73a, ceiling the left endpoint on the dyadic grid of denominator 2^B works for any integer B≥ceil(μ). Use half-open intervals. A decoder may stop with unused bits. No branch history must be transmitted.

### Terminal matching without a strict expansion factor

For each clause distribute 840 units among its incident variables using capacity 840/j on an incidence of a degree-j name, in order until full. After reductions j is between three and eight, so capacities are integers. The reciprocal condition ensures this is possible. Each variable gets at most 840. Add dummy clauses to balance the two parts and fill column deficits greedily. This gives a regular weighted bipartite multigraph in O(L) records where L bounds the literal count. Every real clause uses original incidences.

For N variables choose a power of two P>840(N+1) with P≤1680(N+1). Multiply weights by floor(P/840), then add a separately marked arbitrary perfect matching of weight P mod 840 on each edge. Its total marked weight is less than P. The common degree is P. Repeatedly halve even contributions, rounding odd weights around Euler tours of their parity subgraph alternately up and down. All parity degrees are even and each tour has even length by bipartiteness. Of the two orientations keep the one with smaller total marked contribution, independently per tour. Degrees halve exactly and total marked weight at most halves. At degree one every marked edge has vanished. Thus every real clause gets a distinct incident variable, set to make its matching literal true. Assign unused names arbitrarily and lift.

### Length bound and time

Let N_i count residual names of degree at least i for 1≤i≤9. In the original word each such occurrence costs at least three times its positive name index. Degrees never increased. Therefore n≥(3/2)Σ N_i², ignoring the linear terms and charging one layer at a time. Since N_3≥N_4 and N_1=N_2=N_3, with vector c=(18,18,18,18,11,6,4,3,4),

    100μ = 50N_3+22N_4+11N_5+6N_6+4N_7+3N_8+4N_9
         ≤ c·N ≤ √1494 ||N||₂.

Consequently μ²≤249n/2500, as claimed.

As in R73a let L=floor(n/(3(r+1))) after prefix fixing. The fixed multitape cost for B extra bits is

    O((n + (L+1)² + (B+1)(L+1)) polylog(n+B+2)).

Initial joins, including prefix substitutions and final gap restoration, cost quasilinear time in n. Every subsequent substitution or elimination uses sorted joins on O(L+1) small records. At most L events and their reverse steps occur, with reconstruction records saved on a stack. For the interval decoder keep a rational coordinate, updated by subtracting an offset and dividing by a length. All constants have fixed bounded numerators and denominators. Without reduction its bit width grows by O(1) per branch. Each update is linear in B+L+1 by fixed-integer operations. The terminal parity graph has O(L+1) records, including all marked edges. Follow an unused edge with one scan, closing a tour before starting another. Record the two possible marked costs and replay the tour to apply its choices. A round costs O((L+1)² polylog(n+2)) and there are O(log(n+2)) rounds. Empty terminal instances need no matching. This charges tape movement, initialization, verification and actual answer output.

## R79b · Quadratic native calls

Keep all the quantifiers and conclusions of R73b, replacing its computed record by the above interval code when its original named trial fails and using the residual overflow condition r+ceil(μ)>M. In particular every such overflow satisfies **n>10 M²** for all sufficiently large q. A violating deterministic FP responder would avoid all R73b outcomes with probability above 2^(−m) for arbitrarily large q or exceed the charged budget. Indeed, for r=ceil(M/U) and n≤10M², μ≤√(249/250) M, leaving room for r and rounding eventually. Every fixed coefficient below 2500/249 works. At the top scale n>M², B=M−r, L≤nU/(3M) and the new per-trial time is O((n+n²/M²) polylog(n+2)). Thus the same single decoder flag and the O(M²/(U+2)^(A−c₀)) messages of R73b fit the same [R12a](cycle12.md) bound by increasing fixed slack A. No trial enumerates all records. As before the actual labels in the nonlinear and mixed difference tests are the computed records selected before inspecting slopes. No transfer to raw assignment bits follows.

## R79c · Costs and structure on the actual full-clock miss

Use the single table of [D73a](../D/cycle73.md). For every sufficiently large k and every positive F missed by that table through (n+2)^k there is an absolute C such that, writing K=(k−C)log₂(n+2),

* For every satisfying answer and every r through the distinct name count d, the post-prefix residual has μ≥K−r.
* For every set of b occurring names whose values can make the deterministic simplifications followed by terminal matching succeed, b+log₂ binom(d,b)≥K. This sufficient test includes a residual with all degrees ≤8 and no eligible clause.
* In particular n≥(10000/249−o(1))k²log₂² k. Every fixed deterministic multitape emitter outputting a genuine miss at this table needs at least (40 k²log₂² k)^k steps for all sufficiently large successful k.

To prove the first item, supply r in O(log(n+2)) bits and the relevant R79a record to the D73a decoder. Its running time is polynomial in n for this width. D73a item 2 forces the stated inequality, absorbing rounding, prefix length and logarithmic charges into C. For the second item encode b, the lexicographic subset ordinal and its b bits. Unranking uses polynomial-time binomial arithmetic. The same bound applies. For the third take r=0. Then n≥(2500/249) K², hence n=Ω(k²). Resubstitute log₂(n+2)≥2 log₂ k−O(1). Apply D73a item 3 and monotonicity in n for large k. The constant 10000/249 strictly exceeds 40, absorbing the polynomial factors. A counterexample to any item would yield a forbidden low-cost hint or printer. No efficiency promise is imposed on choosing the subset or satisfying answer.

## R79d · A stability estimate

With the unconditioned core N of an actual miss as above,

    ||N−(100K/1494)c||₂² ≤ 2n/3−10000 K²/1494.

Expand the square using c·N≥100K. In particular a miss within a factor 1+δ of the lower bound (2500/249)K² must have the whole profile within √δ times the Euclidean norm of the displayed center. Violating the estimate would contradict the two inequalities in R79a,c. This is a constraint on literal structure. It implies no general upper bound on the count of solutions with free coordinates.

## Precedents, controls and open limits

The repository comparison uses R73, D73 and the earlier proof and trace indices in doc/RESULT.md, doc/PROVED-RESULTS.md, doc/plan/tensor_pv1/00_PLAN.md and doc/paper/pv1/README.md. The nearest argument is R73's compression by assigning every short clause in full with a common rate. Degree-sensitive measures for branching are established in [Fast Algorithms for SAT with Bounded Occurrences of Variables, p. 3](https://www.ijcai.org/proceedings/2023/0223.pdf#page=3). Compare the power-of-two regularization and dummy-edge halving method in [A simple matching algorithm for regular bipartite graphs, p. 191](https://par.cse.nsysu.edu.tw/resource/paper/2006/060615/A%20simple%20matching%20algorithm%20for%20regular%20bipartite%20graphs%20%20.pdf#page=3). The particular record, finite inequality and unary layer accounting are derived here without a novelty claim.

From atg run python3 -B verify.py --lean. The independent Python 3 control below prints R79 414 1494. It checks the fixed rational inequalities and layer norm. The coverage of terminal matching, implementation costs and asymptotics require mathematical review.

```python
from itertools import combinations_with_replacement
from fractions import Fraction
w=[0,0,0,50,72,83,89,93,96,100]
a,b=993093,10**6
assert 2*a**100>b**100
count=0
for l in range(1,8):
    for row in combinations_with_replacement(range(3,9),l):
        if sum(840//j for j in row)>=840:continue
        count+=1
        if row==(3,3):continue
        v=row[::-1]
        q=[sum(w[j] for j in v[:i+1])+sum(w[j]-w[j-1] for j in v[i+1:]) for i in range(l)]
        m=max(q)
        assert sum(a**t*b**(m-t) for t in q)<=b**m
assert count==414
norm=4*18**2+sum((w[j]-w[j-1])**2 for j in range(5,10))
assert norm==1494 and Fraction(2*norm,30000)==Fraction(249,2500)
print("R79",count,norm)
```

Check especially the degree decreases after a first true literal, marked edges parallel to real ones and the loss of raw-label information. A next test is whether a denominator-free matching construction or further degree reductions can rule out the near-minimal profile of R79d. None of these results excludes an arbitrary polynomial-time selector or proves independence.
