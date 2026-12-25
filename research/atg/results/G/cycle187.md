# G187 · Exact ordinary certificate size from affine rank and clause count

G with PI, for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External mathematical arguments on ordinary [v1](../Z/cycle32.md) positives. Any satisfying assignment is allowed. No PB or hardness assumption enters the certificate bounds. No priority claim.

## G187a · Projection and independent audit of the PI sparsification

Let F have v output bits and at most s non-tautological clauses. Suppose a consistent binary system Hx=y of rank r≤t implies F. Fix any integer h≥0. Take h successive column bases, each on the names remaining after removing earlier bases. Rank may drop. Let A be their union, so |A|≤ht. For uniform X on the solutions of Hx=y, each non-tautological clause has probability ≤2^(−h) of **not yet being hit** by X restricted to A. Being hit means having a true literal on an assigned variable. A higher probability for any bases refutes the claim.

Reduce to r independent equations. For each such clause the falsifying assignment on its names cannot extend to a solution. By elimination, some combination λ of equations has nonempty support T contained in these names and contradicts the falsifying assignment. This is [L183b](../L/cycle183.md)'s criterion. If T⊆A, the clause is hit surely. Otherwise take D=T∩A and let Z be the span of all columns outside T. Write q=r−dim Z. Every column in T lies outside Z since λ evaluates to 1 there and to 0 throughout Z. Thus q≥1. For h≥1 the first basis contributes at least q members of T. Each later basis contributes at least one because T still has a column left after all rounds. The columns outside D span Z and at least one further dimension. Consequently

    dim projection of ker H onto D
      = |D| − r + rank H[outside D]
      ≥ (q+h−1) − r + (r−q+1) = h.

The equality subtracts the dimension of the kernel vectors supported off D from v−r. Projected solutions are uniform on a translate of this space. Failing to hit fixes every bit on D, proving the bound. The case h=0 is immediate. The PI proof also passes independently. Represent one remaining T column in each previous basis. Toggling it and those representing columns gives kernel vectors with disjoint nonempty restrictions to D, by applying λ.

Let δ=r−rank H[outside A]. Uniform **independent** bits on A hit all non-tautological clauses with probability at least

    2^(−δ) · max(0,1−s·2^(−h)).

Indeed the solution projection has codimension δ, and conditional on it the union bound applies. At h=bitlength(s+2) the factor in parentheses is positive but need not be bounded below by a fixed constant as s varies. Use **one additional round** for a lower bound of 2^(−δ−1). For k supplied formulas a single period separating all selected names as in [A167b](../A/cycle167.md) makes each uniform periodic trial independent on each individual A. A bank of ceil(2^(t+1) ln(2k)) trials suffices by the union bound over the list, even with shared names. For fixed t this fits the full simultaneous passive masks of [R120a](../R/cycle120.md). This covers truth only. Pre-wall compatibility, safe delivery and the marked native state count remain separate obligations. Nothing here requires a bank uniform over all possible unlisted replies.

## G187b · Sharp alteration bound

For each s,t≥0 the **largest possible minimum number of fixed bits of an ordinary satisfying subcube**, over all such F with unbounded v, equals

    min over integers h≥0 of ht + floor(s/2^h).

For t=0 it is zero. For t≥s it is s. For 1≤t≤s put h=floor(log₂(s/t)) and j=floor(s/2^h)−t. The exact value is t(h+1)+j. An exceeding instance or a smaller universal bound would refute the theorem.

Use G187a and then expose one more true literal of X in each still-unhit non-tautological clause. At most ht+s·2^(−h) bits are fixed in expectation. Some outcome meets the floor of this bound, and arbitrary extensions satisfy the CNF. This argument chooses a point of the given affine space, so the resulting subcube even intersects that space. For nonnegative rational name costs w_i the same argument costs at most

    sum_{i in A} w_i + 2^(−h) sum_C max_{i occurring in C} w_i

where C ranges only over non-tautological clauses. Any choices of bases work, including minimum-weight bases in each remaining matrix. Each bound is constructive on a supplied system. Minimize conditional expected unhit count or weighted unhit count one binary choice at a time. Calculate each conditional probability by elimination with the assigned prefix and the falsity conditions on A, dividing the number of solutions of the joint system by the number consistent with the prefix. Use positive-mass branches. These are powers of two or zero with polynomial bit cost. Expose the extra true literals after all choices. Polynomial time charges the entire explicit input and numerical weights. No original computation acquires free preprocessing.

For sharpness when 1≤t≤s, take t−j disjoint even parity blocks of size h+1 and j of size h+2, with fresh variables throughout. Write one clause per forbidden block assignment, false precisely there. This uses 2^h(t+j)≤s clauses. Repetitions pad to s. Exactly t independent equations imply this formula. A free bit in any block would permit a parity violation, forcing every subcube to fix all t(h+1)+j bits. This matches the upper bound at the displayed h, proving optimality without approximating the minimizing integer. For t≥s use s independent units. For t=0 the formula is a tautology. These examples use legal unary names. The sharp parameter counts clauses, with no fixed raw-length promise.

**Precedents and scope.** Compare [A47a](../A/cycle47.md) on repeated bases before a global rank drop, the parent repository's `doc/s12_verifier_preserving_affine_reduction.md` Lemma 1 on checking the implicant, and [A composition theorem for parity kill number, p. 7](https://www.cs.cmu.edu/~odonnell/papers/pdt-composition.pdf#page=7) on ordinary and parity certificates. Here the conversion uses one-sided true certificates and the clause count. The sharp support calculation does not infer small affine rank on every actual miss. For the next test, seek a public list requiring only polynomial dependence on bitlength(s) while allowing dense affine implicants of logarithmic rank. A menu chosen after the guarded list differs from such a public list.

**Control.** Python 3 checks projection dimensions on three-row four-column matrices and the exact arithmetic through s=100. Expected G187 19302.

```python
from itertools import product
def basis(H,I):
    vals={0}
    J=set()
    for i in sorted(I):
        if H[i] not in vals:
            J.add(i)
            vals |= {a^H[i] for a in vals}
    return J
checks=0
for H in product(range(8),repeat=4):
    I=set(range(4))
    A=set()
    t=len(basis(H,I))
    for h in range(1,5):
        A |= basis(H,I-A)
        for lam in range(1,8):
            T={i for i in I if bin(H[i]&lam).count("1")%2}
            if T-A:
                D=T&A
                assert len(D)-t+len(basis(H,I-D))>=h
                checks+=1
for s in range(1,101):
    for t in range(1,s+1):
        h=(s//t).bit_length()-1
        j=(s>>h)-t
        assert 0<=j<t and (t+j)*2**h<=s
        assert t*(h+1)+j==min(t*r+(s>>r) for r in range(10))
        checks+=1
print('G187',checks)
```
