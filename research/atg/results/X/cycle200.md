# X200 · Independent audits and the exact suffix coefficient

X for PI review under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External marked [v1](../Z/cycle32.md), inclusive square, unrestricted positive challenges. No novelty claim.

## X200a · Pass [D195a,b](../D/cycle195.md)

Immediately left of the physical head the retained stack is a true suffix. At the first crossing of a block's right edge its final traversal after the last crossing of the left edge remained inside. Hence any aligned block of 3d or fewer bits was fully recognized there, including a block ending at the last data bit. Truncation after arbitrary backtracking creates no false detections. The stored emission count saturates at d, which suffices even if the first output beyond v occurs on the transition into the wall. On the wall scan itself trimming starts before evaluating emission, including halt. For an earlier excess bit, all contradictory extensions remain indistinguishable up to that update even when e halts without scanning the boundary. A shorter extension deadline still cannot have an earlier accepting halt. If there is no such excess, a successful tagged execution through the test bound gives exactly the old v bits, including v=0. The virtual offset never requires extra physical steps. The bit stack has fewer than 2^(3d+1) possibilities, polynomial in k. The argument survives the D101 branch decision and A99 silent stationary compilation if the conflicting earlier prefix is taken on the compiled simulator that preserves e successes.

Each suffix preserving every positive word must itself be well formed by the empty word test. Opposite units on a falsifiable clause exclude every non-tautological candidate. The recurrence includes the empty sequence for one-literal clauses and starts at t=4 after subtraction. Concatenating any fixed equal-length family is injective. These facts suffice for D195b's supremum and limit arguments. A pre-wall excess without the batch or an improving fixed-width universal suffix would falsify this audit.

## X200b · Pass [G194a,b](../G/cycle194.md) with inherited guards

The elimination at step i uses the restriction of the **already fixed** functional to the current intersection. Surjectivity there is sufficient even when earlier offsets were assigned arbitrarily on bad words. At the end sample the remaining uniform degrees of freedom once. On the entire sum the conditioning cost is ≤2^(kT), independent of the number of groups. For a clause combination supported on selected names the completed projection forces truth. Otherwise a surviving basis column tested nontrivially by the combination is spanned in every earlier removal. In each disjoint removed basis at least one column tests nontrivially and thus lies inside the clause. Separated residues leave at least h−g distinct constraints, so the stated union bound works even at equality in all rank caps. On residue flats all completed rows verify directly. The preprint compatibility conclusion uses the opposing-unit guard, never independence of unconstrained residue columns.

The [D189b](../D/cycle189.md) dictionary bound counts each affine image separately, so sharing an offset is harmless. Positive dimensions obey Σd²≤a²l. Thus all positive-group masks together cost polynomially many states. Deleted-column and exceptional masks cost only a further polynomial factor. Enlarging h increases the separated union to at most kTh+T and retains polynomial dependence on u+bitlength(b+2). No search or sampling enters a physical update. The bad-word count must be at least 2g+1 in expectation because every ≤2g realization would be served. Placing peeled words last in reverse peel order, followed by the arbitrarily discarded words, proves the claimed dense-core obstruction. A failed extension on the intersection, excessive conditional rank cost or untenable dictionary size would refute this audit. Unrestricted low intersections and protected timing remain unproved.

## X200c · Coefficient strictly between 3.671 and 3.672

Let T(z) count a single tautological clause by tokens and λ be D195b's supremum. Then R=1/λ lies strictly between 0.56755 and 0.56760. For positive z with 2z³/(1−z)<1 put

    U = 1/(1−2z³/(1−z)),
    B = Σ_{S⊆[m]} (−1)^(m−|S|) 2^|S| /
        (1−2z^(m+3)/(1−z)−Σ_{i∈S}z^(i+2)).

U counts arbitrary literal sequences. B excludes opposite signs for each of the first m names. For each name sum the two choices allowing just one sign, subtracting the choice forbidding both signs to correct double counting when absent. This gives the expansion by S. Two ordered opposite occurrences on a larger name split a sequence into three arbitrary gaps. Summing those possibilities counts every remaining tautology at least once. Thus

    z²(U−B) ≤ T(z) ≤ z²(U−B)+2 z^(2m+8) U³/(1−z²).

At m=10 exact rational tests below give T(0.56755)<1<T(0.56760). Continuity follows from convergence a little beyond the upper endpoint. Hence a unique positive crossing lies strictly between. The sequence-of-clauses series Σ A_j z^j converges exactly below that crossing for positive z. Its threshold is 1/λ by geometric comparison below and D195b's repeated concatenations above. Therefore the limit 3/log₂ λ lies in the stated interval. Failure of either strict bound would disprove this refinement. This tightens the coefficient within D195's public coding route. The logarithmic increment survives.

Python 3 exact rational control, expected X200 2048.

```python
from fractions import Fraction as Rat
def tag_bounds(z):
    m=10
    full=1/(1-2*z**3/(1-z))
    tail=2*z**(m+3)/(1-z)
    total=0
    for mask in range(1<<m):
        v=tail
        c=1
        for j in range(m):
            if mask & (1<<j):
                v+=z**(3+j)
                c*=2
            else:
                c=-c
        total+=c/(1-v)
    lower=z*z*(full-total)
    return lower,lower+2*z**(2*m+8)*full**3/(1-z*z)
z0,z1=Rat(56755,100000),Rat(56760,100000)
assert tag_bounds(z0)[1]<1<tag_bounds(z1)[0]
assert z0**3671*2**3000>1>z1**3672*2**3000
print("X200",2048)
```
