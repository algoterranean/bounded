# E62 · Near-square intervals for one native program

Cycle 62, E, revision 1. Proposed proof for PI and independent hostile review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [native traces](../L/cycle22.md), [E54](cycle54.md), [E59](cycle59.md), [PI-69–72](../../proofs/parity53.md), [PI-75](../../proofs/compact55.md), [PI-84](../../proofs/collection61.md). No separation hypothesis. The machine uses the original v1 transition table, unary-name SAT syntax and inclusive deadline.

## E62a · One unrestricted native table and local circuit evaluation

Let a≤N≤s be positive integral dimensions along an unbounded sequence with a,N divisible by three and m=a². Suppose m/s dominates every fixed power of log a. Use specified shallow dimension tests or certificates as in E59. For example N=s can be the largest multiple of three through a² divided by 2^ceil(√ceil(log₂ a)). In a model of the true universal nonuniform parity expansion, hence also its V⁰(2) reduct, we may impose all of the following at one a above all standard numerals.

1. One valid native table P of raw length less than m/c for each fixed standard positive integer c has full traces through (r+2)² for every raw word of length a≤r≤N. It halts by that deadline. Acceptance gives an actually emitted verifying word. Every internal verifying assignment forces acceptance. This includes malformed words with the required rejection.
2. Every represented ordered circuit with at most s gates has its full evaluation on every represented input of at most s bits.
3. A represented family supplies at each admissible r in the interval an m-row list of r-bit words without a represented SAT decision bitmap, hence without any rectangle of complete native traces.

Consequently, above each **fixed standard floor** the collection assertion that every such P of length at most m, in the presence of the local evaluation grant, answers every such list by a represented bitmap is independent. Its negation requires such dimensions and a single table and counterexample list at one admissible length. Standard truth follows by finite concatenation. The stronger simultaneous countermodel above proves the other direction. A derivation of the collection assertion would refute this proposal.

### Tape implementation of the transpose

Use J chronological slots for the finitely many native requests including required discrepancy tests. Put L=ceil(10s log₂²(a+2)). This covers tags, the entire framed raw word, the decision, and a full framed output. Pad with zeros. PI-75 gives a fixed ternary linear map on L symbols of constant relative distance with M=Θ(L) outputs. There are d=ceil(log₂ L)+1 successive sparse layers A_i, each with 12L edges counting repetitions. Write the forward layers as x_0=x, x_i=A_i x_{i−1}. The final codeword is the sum over i=0,…,d of W_i x_i, with each W_i having one weighted edge for each of its M output positions. The graph and weights are chosen before the bank is sampled.

Sum K=ceil(log₂^B(a+2)) independent raw trits in each column to form z of length M. Unroll these MK steps directly in the control. At a summation step the three accumulator versions use the same raw trit, selecting the next accumulator state by a destination among three fixed states. After each column write its sum to the first tape, advance and reset. Rewind by M. These table fields are projections or constant-depth functions of one raw trit even under binary destination coding. The other work tape may contain arbitrary old data. Keep the input stationary.

Compute from i=d down to 0

    t_i = W_iᵀ z + A_{i+1}ᵀ t_{i+1},

omitting the second term at d. This gives the desired L trits at t_0. Carry z at every layer. One layer is a fixed map from the contiguous vector (z,t_{i+1}) to (z,t_i), with the second source field absent initially. Its edge count e is at most 2M+12L including the identity edges for z. Source and target lengths are at most M+L each.

* Scan the source once. At each vertex hold the head while copying the trit times the prescribed coefficient once for each outgoing edge onto the other tape. Advance the source once per vertex even at degree zero. Rewind both by their scheduled lengths. The cost is at most 2(e+M+L) transitions plus a constant for phase changes.
* Order the e contributions by their destination. Fix a target permutation with repeated destinations consecutive. For every binary digit of the target rank from low to high, scan twice copying the zero group then the one group to the opposite tape, overwriting old data. Rewind the source after each scan and the destination after both. Each digit costs at most 5e transitions plus constant overhead. At every scan ordinal the copy decision is fixed by the edge order after the preceding passes. This is [E54](cycle54.md)'s stable permutation with no position tags. Transpose fanout can be unbounded and is fully paid by e.
* Sum consecutive contributions in the three control versions. On each destination write and advance once, even at empty incoming groups. Restore both heads to zero. The same bound 2(e+M+L) plus constant applies. The role of each tape is fixed by the schedule, so no copy is needed to exchange them.

Thus the decoder uses O(MK+L log² L) steps and running states. Each scheduled transition has at most three accumulator versions. Zero-degree destinations and all identity copies are included. Read t_0 after skipping the retained M cells, interpreting one as Boolean true. Work space per tape is O(L). Neither graph edges nor transposed wires are a free random-access data structure in the machine.

Follow [E54a](cycle54.md) with N presence and data pairs apiece for the input and output, activation and acceptance flags, comparison starting after the left sentinel, rewinds on nonmatch and no emission until an accepting match. Allow the extra initial M-cell skip in positioning and rewinding the decoded tape. Marked words use the [L22](../L/cycle22.md) convention. Keep both heads at zero on entry to the next decoder. The additional phases have a fixed number of flag versions per step and cost O(M+N) steps and states. Unused transitions can default to rejection. Terminate at the first active match. For q running states, serialize all 36 rows at every state, charging exactly

    q+1+36q(ceil(log₂(q+2))+12)

bits. For any fixed J,B this and the total running time are o(m), since q=O_J(LK+L log² L), L=O(s log² a), and log(q+2)=O(log a). This checks the smallest deadline even including the initialization of every visited slot. There is no external advice tape or free preprocessing.

### Finite fragments and review of PI-84

Use the PI-84 list generator with floor(m/2) independent trit sums, two residue indicators each and one filler if needed. The cores cost o(a) v1 bits. Complete them at each admissible length by the eight- and eleven-token tautologies of E59. Truth agrees by projecting and extending assignments, including the empty case. Their represented family is shallow in the generator. Native queries use the original words directly. They require no internal padding to a common endpoint.

At step j freeze every other bank and the generator. Monitor the normalized guards and whole raw queries through this native call, including previous stops by the installed prefix, and the protected discrepancy bit from each disagreement starting at its own edit. Use a default on a bad provisional prefix. Also monitor all normalized auxiliary circuit requests on this prefix. One-hot pointer validity and conversion to binary are shallow. The resulting inputs and guards occupy O_J(s log a) bits. In testing equality to a fixed cell, hardwire auxiliary replies on the cell's normalized inputs and check every recomputed input. This inductive check is essential, since arbitrary evaluation is deep. Genuine evaluation is used externally in each standard sample.

The complete earlier visited decoder work histories are fixed, including the three accumulator versions, because these banks are frozen. At a fixed r, input head and rewind positions are predetermined on each route. Comparison bits are prefix conjunctions. A fixed matched payload determines the entire emission history. One may enumerate polynomially many lengths and the fixed number of routes in parallel. Halt tails, unused cells and static fields follow E54a. Prior trace queries may inspect P in full, but its fresh slot data enter through the individual trit projections only. No old successful path executes a fresh slot. Recompute old fields on every edit. Match validity and the corresponding raw requests persist without equating the displayed histories.

The membership test is therefore shallow in the fresh bank. The exponent of its polynomial size is bounded before choosing B, since total serialized size and all trace lengths are polynomially bounded in a for every fixed B, with the eventual threshold allowed to depend on B. Use PI-69 and PI-75 with B sufficiently large for this fixed fragment. Any cell of mass at least L^(−L) admits the desired payload at relative mass exp(−O(L)) or larger. Install actual standard acceptance or rejection for the normalized word and an actual verifying answer if accepted. Use an inactive entry for an out-of-domain call. Repeated calls stop at their first match. The loss for discarded cells is bounded by

    a^O(J) exp(O_J(L+s log a)) L^(−L) = o(1).

For the reverse estimate freeze all banks in the original product distribution. Guess all prior discrepancy indices and auxiliary reply vectors. On successful prefixes a whole candidate is shallow in the generator by the same trace simulation. By PI-70 a perfect bitmap costs exp(−Ω(m)), which absorbs a^O(J) exp(O_J(L+s)) since L=o(m). Choose a wrong bit and require its row evaluation. A single omitted bitmap at a suffices, since for each r the padded family has identical row truths. Compactness and ground closure as in PI-71 give the stated model. This audit uses only bounded-interface extra calls outside the old schemes.

## E62b · What the construction cannot supply

At N=a² the literal framed key already requires 2m trits before output or amplification. Even visiting one such unrolled slot on a shortest word violates the time estimate and its serialized size violates the budget. This failure only concerns this layout. Separately, a grant through ηm gates for fixed standard η>0 admits every fixed standard multiple of m gates by [X61b](../X/cycle61.md). For this unrolled design an unconditional extractor for all slots takes O_J(MK+L log L) gates by the raw projections and PI-75. Whenever the layout, that extraction circuit within O(m), and the universal match requirement are available, X61b's absent satisfiable word argument applies verbatim to the native table. It gives no general extractor for arbitrary native tables.

This does not achieve H40-SQUARE. The interval omits short inputs, the cap is measured against a, and the favorable scale need not be cofinal. The next obstruction is to replace literal key equality while retaining the first-match guarantee for earlier rejecting calls. No conclusion follows about the uniform FP selector or PV₁.

**Reproduction.** Run python3 -B verify.py --lean from atg for inherited controls. The following finite check tests the sparse transpose recurrence including empty destinations and repeated edges. Expected output is 27. It does not test compactness or asymptotic bounds.

```python
from itertools import product
A = [(0,1,1),(0,1,1),(2,0,1)]
W = [[(0,0,2),(2,1,1),(0,2,0)],[(1,0,1),(1,1,2),(0,2,1)]]
def mul(edges,x,rev=False):
    y=[0]*3
    for i,j,w in edges:
        if rev: i,j=j,i
        y[j]=(y[j]+x[i]*w)%3
    return y
def plus(x,y): return [(i+j)%3 for i,j in zip(x,y)]
def dot(x,y): return sum(i*j for i,j in zip(x,y))%3
xs=list(product(range(3),repeat=3))
for z in xs:
    t=plus(mul(W[0],z,True),mul(A,mul(W[1],z,True),True))
    for x in xs:
        assert dot(t,x)==dot(z,plus(mul(W[0],x),mul(W[1],mul(A,x))))
print(len(xs))
```
