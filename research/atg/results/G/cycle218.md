# G218 · Correcting the binary slots with all wires exposed

G, Cycle 218. Proposed results for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md), [G212c](cycle212.md), [G74](cycle74.md), [X75a](../X/cycle75.md). This concerns the quadratic gate question over the true universal AC⁰[2] expansion and V⁰(2). The SAT words remain ordinary v1. The gates are for a represented Boolean device. They are not an implementation on the native two tapes.

## G218a · The physical slots

For every fixed finite fragment with J≥1 response stages use the θ, binary hidden coordinates and budgets of G212c. Write T=n^(1/2−θ+o(1)) for any common integer upper bound on its t_i, allowing additional fixed logarithmic factors. At each stage there is an injective linear encoding of b=Θ(n) bits into b+o(n) bits and an ordered binary gate decoder correcting any T altered positions. The stage including the hidden coordinates costs o(n²) gates. Every exposed wire outside the hidden banks belongs to AC⁰[2] on the raw inputs and individual bank functions. Every encoded target coordinate is a parity of record bits. A violation of the gate, wire or correction guarantee for unbounded n at fixed fragment size would refute the assertion.

**Checks.** Take a prime q of order n^(1/2−θ/2), for instance by Bertrand's postulate, or a field of order a power of two in the same range. Preassign the b indices distinct polynomials P_i of degree ≤2 over this field, possible since q³>b. Polynomial evaluation specifies the fixed wiring only. Store the b message bits and q² checks, one for each pair a,c, being the XOR of all message bits j with P_j(a)=c. With z the actual, possibly corrupted, coordinates, the q estimates for bit i are

    z_(a,P_i(a)) XOR (XOR of z_j for j≠i with P_j(a)=P_i(a)).

Corruption of check bits affects at most one estimate per bad check. Each erroneous j≠i affects at most two estimates by the root bound. Bit i itself is omitted. At most 2T of the q estimates err regardless of their locations. Compute all bucket sums from the systematic positions once per a, and cancel z_i in the appropriate sum when combining with the noisy check. This uses O(bq+q²) gates. All intermediate linear sums are parities on subsets, with binary XOR gadgets giving only constant further depth in the external description.

**Near unanimity.** The error fraction 2T/q≤n^(−θ/3) eventually. For a q-bit estimate vector take the AND of q independent groups. Each group ORs q independent tests. A test ANDs c=ceil(12/θ) uniform positions sampled with replacement. When the true bit is one, a test fails with probability ≤c n^(−θ/3), so the whole circuit fails with probability ≤q(c n^(−θ/3))^q. When it is zero a test passes with probability ≤n^(−4), so false acceptance has probability ≤(q n^(−4))^q. Both bounds are o(2^(−q)). Fix one list of samples simultaneously correct for every promised vector by the union bound. The same list works for every coordinate. This is the standard random alternating construction for promise majority, here with a vanishing error fraction. Compare the discussion on [page 16 of Size Bounds on Low Depth Circuits for Promise Majority](https://eccc.weizmann.ac.il/report/2020/122/revision/3/download/#page=16). No uniform construction of the list is assumed.

Ordered binary trees realize all these operations in O_θ(bq²)=O_θ(n^(2−θ)) gates. Every internal node within an AND or OR tree is the same connective on a specified subset of that level's inputs, so all intermediate wires are shallow. This remains true outside the near-unanimity promise. The extra parity bits cost q²=O(n^(1−θ))=o(n). Each of b+q² hidden coordinates uses ceil(log₂ n) odd majority blocks of order √n, with O(√n polylog n) ordered gates by balanced binary addition, including constants. Total hidden cost is O(n^(3/2) polylog n). Each fixed number of stages therefore fits the exact n² gate cap for sufficiently large n. The topology and sampling choices are fixed in the finite standard realization, without serving as a new operation in the model.

**Routing.** Use an active bit, full normalized n-bit word, correct decision and fixed zero fields for invalid calls. Mask raw bits before each hidden computation, including its internal wires, when an earlier active match has occurred. Raw constants stay visible. The mask is shallow given the preceding comparisons. An internal masked bank function equals a shallow selection of the enabled single-bank function or its constant disabled value. Compare the corrected word to the input by bitwise equality and a tree of ANDs, taking the first active match. J is fixed, so the composed guards are still shallow. On an active path ending in slot i, all later arithmetic is disabled. All earlier wires remain shallow on raw data and functions of individual earlier banks, even on provisional histories with arbitrary incorrect words. To obtain the query for slot i from responses at stages j<i, truncate each such response after j, supplying a deterministic provisional value on failure to find a match. It suffices to define this by evaluating the full circuit with the subsequent bank enables forced off and selecting a default if no match occurs. Use a separate deterministic guard for requests outside the n-bit domain. At every correctly installed history, a valid request matches by its stage at the latest. A repeated request may stop earlier, with the same decision and physical evaluation. The accepting witness is supplied externally by the fixed response rule on the word, with no witness storage in a slot, as in X75a. Distinguish a malformed n-bit word, stored with decision zero, from an out-of-domain call.

## G218b · The upper count including corruptions

For a fixed fragment and fixed address and patch choices as in G74, suppose the real response and prediction products have G74's pointwise approximation guarantee, degree D+rd for r outputs, D=n^(1/2+o(1)), d=polylog n. Then the probability of simultaneous installation within T on each of the L_i=b_i+q² encoded hidden coordinates per slot (at most T errors *per slot*) and perfect patched prediction of m≤n binary row labels is at most

    2^(−Σ L_i−m+o(√n)).

A violating family on arbitrarily large lengths would refute the claim. This is the joint upper estimate, with no assumption of successful intermediate resampling.

Fix an error pattern at each slot, replacing the target by its XOR with this pattern. This adds constants only. Applying G74's product construction after the parity encoding costs a polynomial number of approximated shallow outputs per stage. Current decision bits can be guessed at cost 2^J here. On the retained true success set, earlier words have the correct reconstructions by G218a. Apply the G212c scores and one extra stage J+1 for the list labels, with an even bonus parameter B_(J+1) of order n^((J+1)θ). The list-label majority lengths of order √n/log^c n in G67b still give superpolynomially small probability that all blocks of a bank are high. With C_i as in G212c, whenever at least t_i pivot factors occur in stage i, remove t_i of them simultaneously. Substitute each by the predicted label plus nonpivot majorities in its bank. Expand the nonpivot factors first, so no monomial index changes. The prediction products cost at most (D+t_i d)C_(i−1), less than t_i B_i/2. Thus all resulting terms have lower score. Induction bounds rank by the count of terms with fewer than t_i pivot factors at each stage, as in G74a. The loss above the desired powers of two is exp(O_J(Σ t_i log n)). Fixing coins in G74 loses at most another factor two. Summing over the error patterns costs exp(O_J(T log n)), still exp(o(√n)). If m<t_(J+1) the bound simply pays for all that stage's bits. These estimates are uniform in the prior address guesses.

This would leave the full patch deficit at u=ceil(√n) if a simultaneous lower bound on consistent histories with discrepancy choices were available. The upper count cannot supply this lower bound. A forbidden extrapolation is using G74's constant-accuracy product polynomial to discard a false transcript in a rare lower-bound event at negligible relative cost. In particular, using O(√n polylog n) random linear tests on the candidate vector to force exponentially small error for its emptiness multiplies, rather than adds to, the degree of constructing that vector by G74. This direct amplification is insufficient for the asserted D. The implementation and upper count make no claim that this transfer is impossible by other means.

**Control.** Python 3 checks 21,504 estimates for a small fixed code and all single-coordinate errors. It tests the estimate bound, not the asymptotic promise circuit.

```python
from itertools import combinations,product
Q=7
L=6
P=[(x,x*x%Q,x*x*x%Q) for x in range(L)]
def h(i,a):
    c,b,d=P[i]
    return (c+b*a+d*a*a)%Q
def msg(v):
    z=list(v)+[0]*(Q*Q)
    for a in range(Q):
        for i in range(L): z[L+Q*a+h(i,a)]^=v[i]
    return z
count=0
for v in product(range(2),repeat=L):
    for E in [()]+list(combinations(range(L+Q*Q),1)):
        z=msg(v)
        for j in E: z[j]^=1
        for i in range(L):
            p=[(z[L+Q*a+h(i,a)]+sum(z[j] for j in range(L) if j!=i and h(j,a)==h(i,a)))%2 for a in range(Q)]
            assert sum(b!=v[i] for b in p)<=2*len(E)
            count+=1
print(count)
```
