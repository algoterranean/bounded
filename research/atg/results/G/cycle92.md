# G92 · How much can a change of coordinates buy?

G, revision 1 for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed mathematical results. All finite calculations are external. No complexity assumption. Use [PI-109](../../proofs/seeds86.md)'s cost C(S) on a binary vector space. Write A(g) for the sum of absolute normalized Fourier coefficients. Thus 1+C(S) minimizes A(g) over mean-one g nonpositive off S. Empty success costs infinity. The application retains [R12a](../R/cycle12.md)'s full v1 table, all admissible menus and payloads, arbitrary formula choice and any verifying answer through the inclusive (n+2)² deadline.

## G92a · Exact weighted cost for vector quadratic residuals

For every vector Q of k binary polynomials of degree ≤2 on m bits x and nonempty H in k bits let S={(x,z) : z+Q(x)∈H}. Let r_c be the rank of the polar bilinear form of c·Q, for each k-bit c. Then

    C(S) = min_G Σ_{c≠0} 2^(r_c/2) |Ĝ(c)|,

where G has mean one and G≤0 off H. A single disagreement falsifies the result. In particular if H={0}, then 1+C(S)=Σ_c 2^(r_c/2), multiplicative under juxtaposing independent graphs.

For each h the map (x,z) ↦ (x+h,z+Q(x)+Q(x+h)) is affine bijective and preserves z+Q(x). Average g over all h. This preserves feasibility without increasing A by convexity and permutation of Fourier coefficients up to signs. The average is G(z+Q(x)) since the translations act transitively on each residual fiber. In its expansion each c contributes a disjoint z frequency and the x spectrum of the sign of c·Q.

For a scalar polynomial p=c·Q, square a normalized sign coefficient at u. Substituting the two summed inputs x and x+h makes the inner average over x vanish unless h is in the radical of the polar form. On this radical the remaining sign has exponent p(h)+p(0)+u·h, linear in h. Thus the square is zero or 2^(−r_c). Parseval gives absolute sum 2^(r_c/2). This proves the weighted formula. If H={0}, every Ĝ(c) is at least one by subtracting the mean and using G≤0 off zero. The normalized point indicator attains all those bounds.

**Whole SAT relation.** Use 3k names x_i,y_i,z_i. Force all z_i=0 and include tautologies on x_i,y_i. Apply the disjoint gates z_i ← z_i+x_i y_i. The new relation z_i=x_i y_i is expressed by (¬x_i∨¬y_i∨z_i), (x_i∨¬z_i), (y_i∨¬z_i). These two ordinary v1 CNFs each have Θ(k²) bits by unary names. The uniform width-at-most-three presentation allows every satisfying answer. The costs are exactly 2^k−1 and 3^k−1 since r_c=2 wt(c) in the second case. Both are solved by all zeroes. Thus even an exponential ratio on complete CNF relations coexists with a common cheap answer. This extends [PI-115](../../proofs/local90.md)'s single parity guard to ordinary conjunctions.

## G92b · Distortion with arbitrary reuse and nonuniform descriptions

For **any** map f from b seed bits to d answer bits partition the domain into nonempty affine cells A_j on each of which f is affine with image dimension r_j. Define

    D = Σ_j Pr(A_j) 2^(d−r_j)

under uniform input. For every S with nonempty preimage,

    1+C(S) ≤ D (1+C(f⁻¹S)).
    C(S) ≤ D C(f⁻¹S)    if f sends uniform input to uniform output.

A violating map, partition and set refute the corresponding inequality. No inverse, description length, circuit depth, order or uniformity assumption enters.

Take an optimal seed test g. Push it forward as h(y)=2^(d−b)Σ_{f(x)=y} g(x). Mean one and the required signs survive, including at outputs outside the image. Each input character restricted to one cell either cancels on every nonempty fiber or is constant there up to a sign depending affinely on the image point. In the latter case its push is a signed character times the image coset indicator scaled by Pr(A_j)2^(d−r_j). Indeed the linear functional trivial on the kernel descends and extends to the ambient output by a basis extension. A coset indicator has Fourier norm one, by averaging the characters of its annihilator with translation signs. Triangle inequalities give the first assertion. For uniform output the push of 1 is 1, so apply the same argument just to g−1. Also each summand of D is then at most one by positivity of the other cell masses.

**Composition and tensor products.** Minimize D over partitions. This minimum is submultiplicative for composition and independent products. For products take product cells. For composition with a second map to e bits, let its cell B have dimension k and image dimension s. Intersect f(A_j) with B. Discard an empty intersection. At intersection dimension h, the refined cell has mass Pr(A_j)2^(h−r_j) and final image dimension at least s−k+h. Its charge is at most

    Pr(A_j)2^(d−r_j) · 2^(k−d)2^(e−s).

Sum over j,B. A constant answer map has D=2^d even when its description is free. A rank d−u affine assignment restriction has D=2^u. For a bijection D simply counts pieces, and the inverse admits as many pieces by taking images.

**Gate cost.** A circuit with arbitrary XOR, constants, reuse and t binary AND gates is affine on at most 2^t pieces. Process gates topologically, splitting each current cell by the first operand of each AND, already affine there. Both outputs of the split make that gate affine and all later users share this restriction. Compare [Kulikov's lemma, Lemma 5, §2.3](https://eccc.weizmann.ac.il/report/2018/174/revision/2/download/#page=7) on the scalar parity decision tree. For regular maps (uniform output) C(S)≤2^t C(f⁻¹S). The coefficient 2^t is sharp. Take the inverse of the disjoint gates applied to the even-parity guard of PI-115, orienting S to have the curved boundary. G92a with the single scalar sum of products and a linear change of z gives C(S)=2^t versus preimage cost 1. Consequently even arbitrary ancillary input bits and sharing cannot save a single AND in that regular transformation.

**Application to actual misses.** Fix rational 0<γ<1/3, H=⌈n^γ⌉. By [R90b](../R/cycle90.md), eventually in q on every R12a verified miss, with d occurring names, **simultaneously for every f above with nonempty successful preimage**,

    D (1+C(f⁻¹S)) ≥ 1+4H.

In particular for every regular t-AND map, 2^t C(f⁻¹S)≥4H. A falsifier needs unbounded q, a fixed γ, and qualifying violations. The maps may vary with the table, proof, selected challenge and even unknown answer. The argument needs none on tape. It bounds the potential benefit of such descriptions by pushing a hypothetical test to the original coordinates. [R90b](../R/cycle90.md) uses a fixed zero-message emitter of sequential time O((d²H²+nH³) polylog n), including preprocessing, storage movement, output and verification. Since d²=O(n), a violation would make this emitter succeed with fixed power slack, contradicting replay. No computational access to a mathematical minimizer is required. This complements [R91b](../R/cycle91.md), which permits much larger uniformly available circuits. The new conclusion is an AND lower bound for regular recoding to low cost. It gives no lower bound on solving the challenge by unrelated means.

## G92c · Both kinds of nonlinearity are necessary at the four sites

For every width r≥1 and integer budget B≥0 in [G85a](cycle85.md), under either of the following separate restrictions the exact optimum is

    2^(−ceil max(0,r−B,(2r−B)/3)).

The restrictions are affine bijection with arbitrary protocol, or arbitrary bijection with affine protocol. A higher success in either class or failure of the G85a construction falsifies the statement. Inputs x,y,z are independent uniform r-bit words. The four views yz,xy,xz,yz must output ab,ac,ac,bc under fixed directed private slots charging one bit per recipient. All local work and reuse are free. Fix independent random tapes and average at the end.

For affine recoding let R_y,R_z be ranks of the y,z blocks of the target ac. Its total rank is 2r, so R_y+R_z≥r. Let the slots into sites 2 and 3 number v and w. At fixed x,y, site 2 can respond in at most 2^v ways while the desired output is uniform on 2^R_z values. Similarly site 3 has bound 2^(w−R_y). Sites 1 and 4 together at fixed y,z have at most 2^U replies for U incoming slots, against 2^r distinct triples. Thus −log₂ p is at least the **integer** max(0,r−U,R_z−v,R_y−w). This integer is at least r−B and at least (2r−B)/3 by summing the last three deficits.

For affine protocols all outputs are affine in the initial triple. The domain on which repeated coordinates agree is empty or affine. On that domain the assembled triple is affine. Since the chosen bijection is injective, its agreement count is at most the number of distinct assembled triples. Restrict to a complement to the kernel in the direction space of that domain, translated through one point. The assembled map is injective there and extends by completing bases to an affine bijection of the full triple space. It succeeds on at least as many inputs. Apply the first case. The G85a lower construction belongs to both classes.

At width two and budget three the [PI-111](../../proofs/nonlinear87.md) optimum 40/64 therefore requires both forms of nonlinearity, since either restriction gives 32/64. This is a statement about private delivery. The scanner of [E86](../E/cycle86.md) can bypass those views.

## Checks and next question

Closest comparisons are [PI-113](../../proofs/recoding88.md), PI-115 and R91c, and the repository's doc/plan/tensor_pv1/572_PARTIAL_COLLECTION.md for small-bias tests. Compare the [Fourier algebra norm, Chapter 23](https://cs.mcgill.ca/~hatami/Boolean_function_analysis.pdf#page=139). The affine splitting and quadratic spectrum facts are standard. No priority claim. Review the direction of pushforward, affine extension on each piece, uniform-output condition, and unrestricted choice of witnesses. An open test is whether verified proof production gives even one low-cost preimage with small D on an actual selected challenge. Neither PV₁ nonproof nor NoRef₂ follows here.

Run the Python 3 fence with assertions enabled. The finite checks sum the Fourier mass of graph indicators and exhaust small affine deficit parameters. They do not verify optimality or asymptotics.

Expected output is `G92 81 48`.

```python
from itertools import product

for k in range(1, 5):
    n = 1 << k
    vals = [int(z == x & y) for x,y,z in product(range(n), repeat=3)]
    for j in range(3*k):
        t = 1 << j
        for i in range(len(vals)):
            if not (i & t):
                a,b = vals[i],vals[i+t]
                vals[i],vals[i+t] = a+b,a-b
    assert sum(map(abs, vals)) == 3**k*n*n

for r in range(1, 7):
    for B in range(2*r+1):
        deficit = min(max(0, r-B+v+w, r-y-v, y-w)
                      for y in range(r+1) for v in range(B+1)
                      for w in range(B-v+1))
        assert deficit == max(0,r-B,(2*r-B+2)//3)
print("G92", 3**4, sum(2*r+1 for r in range(1,7)))
```
