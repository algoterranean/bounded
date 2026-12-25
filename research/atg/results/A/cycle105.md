# A105 · Sharp universal width for R103's output test

A, Cycle 105. Independent audit and proposed proof for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use all marked v1 programs e on the actual positive n-bit word F with supplied witness a. Include the final (n+2)² update. No complexity assumption. Width here measures an affine injection in the raw formula bits over the binary field, centered at F.

## A105a · Audit

I pass [R103a–c](../R/cycle103.md) as scoped. In R103b, freezing the initial m complete units leaves a literal refuting any demand of one on j≤m. For j>m, every nonstroke held fixed is a hard barrier to a longer name even if a different parser history is possible. Their count is exactly four per unit. The fixed answer default zero is essential to that particular example. In R103c the 11-token filler changes by a sign without affecting validity. The resumed one-stroke prefix followed by an immediate end still represents name one. With two cuts inside the same run the middle piece cannot gain length, since its new initial stroke replaces at least one removed stroke. For the long-run middle edits the first and last residual runs have at most 3M/5+3 strokes, and any middle piece is even shorter. These bounds justify the length test including a timed acceptance of the wrong length. A correct-length answer falsifying one dominant clause requires separate treatment.

## A105b · Every miss yields width Ω(n^(2/3))

For every sufficiently long actual verified miss, one can construct in FP an affine injection P through F of dimension r=Ω(n^(2/3)), positive at every point with efficiently obtainable witnesses. There are ℓ=O(√n) coordinates of the timed output, allowing the acceptance and binary length fields as in R103c, such that agreement with the center on these coordinates implies a genuine miss. This applies to any selected miss. A failure to supply the stated width or a successful matching point falsifies the construction.

**Proof.** Use R103c for its covered cases. Otherwise write T=n/3 in tokens, C for the unique false clause at the accepting answer b, and B for the number of tokens outside C. If B≥T^(2/3), protect C and use R103c's independent 120-token replacements on either side. There are at least B/120−2 blocks. Freeze the distinct coordinates of C in b, numbering at most √(2T) by the stroke count. The clause stays false whenever a correct-length answer matches. Other failures already suffice.

If B<T^(2/3), let j be the least name absent from **outside C**. Thus j≤1+√(2B). Use [PI-120](../../proofs/splice101.md) on disjoint blocks of j+40 tokens strictly inside C, excluding both boundaries. Demand value 1−b_j using the default zero for missing bits. There are at least

    floor((T−B−2)/(41+√(2B)))

blocks, hence Ω(T^(2/3)). A changed block inserts a complete clause where neither boundary token occurred before. Thus the nonzero differences have disjoint supports even if j already occurs in C. Every nonzero mask destroys the only old clause possibly using j. All fragments of it are rendered tautological by the two bridges at each cut, including fragments shared between consecutive replacements. No outside clause uses j. Resize a to the parsed maximum and impose the demanded bit. This supplies a witness for every nonzero mask, with a itself used at zero. Matching the single center bit fails on every nonzero mask. At zero failure was given.

For fixed B the two constructions give width of order at least max(B,T/(1+√B)) in this dominant case, up to absolute constants for large T. Under PI-120's explicit simulation hypotheses, r−ℓ−t−p≥ceil(log₂(k+1)) suffices to extract k distinct noncenter misses by freezing t products and p tests and solving the affine equations. All parsing, traces, block maps, elimination, witness generation and direct checks cost polynomial time and space in n, |e|, the supplied simulation size and unary k. No hypothesis that the simulation is cheap follows. This is an external mathematical proof.

## A105c · Matching obstruction even for the entire output

The universal exponent cannot be raised for this test. For m≥2 use unit clauses pinning names 1 to m−1 true and m false. Append one clause consisting of positive name m+1 followed by m² copies of positive name m. Let e ignore its input, emit the pinned bits followed by zero and accept. This takes m+1 updates with a chain of states. The formula is positive by flipping just the final bit. Its only false clause occupies a fraction tending to one. The length n is Θ(m³).

Any raw affine injection through this word whose points are all positive and must be missed on matching the center output has dimension O(m²). Indeed all runs give exactly the same output. Freeze the units, the opening and closing of the large clause, its first literal and the sign and end of each repeated literal. This costs O(m²) homogeneous equations in the mask. Only the m-stroke interiors of repeated literals can vary. Every valid changed point has exactly the old maximum m+1 since no changed run can cross the fixed separators. In the first changed run the unchanged positive sign must be followed by a nonempty **shorter** stroke run. Otherwise all m strokes would still be present. Thus a pinned true literal satisfies the clause containing m+1. Any further clauses created by the edits use only pinned names. Positivity forces them to be satisfied by those pins. The center output therefore solves this point. This contradicts the matching requirement, so the kernel contains only zero and gives the bound.

This strengthens R103b's obstruction for a different target. It defeats even observing all timed output fields together, with correct-length acceptance. It concerns the affine positive domain through the specified center. A nonlinear seed map or an output test also inspecting the input is a different question. No implication to unrestricted Many or independence follows. Compare [normality and affine subspaces](https://www.nist.gov/publications/constructive-relationships-between-algebraic-thickness-and-normality) for the general theme. No external theorem is needed and no priority is claimed.

### Finite control

Python 3 tests one edited run between its preserved sign and end, allowing new clause boundaries. The Boolean parameter records the truth of the initial literal m+1. For changed positive words the pinned output must work. Expected output `A105 13`. The proof above handles simultaneous edits.

```python
from itertools import product
def test(m,z,last):
    value = last
    i = 0
    while i<len(z):
        if z[i]==']':
            if not value or z[i:i+2]!='][':
                return False
            i += 2
            value = False
            continue
        if z[i] not in '+-':
            return False
        j = i+1
        while j<len(z) and z[j]=='s':
            j += 1
        if j==i+1 or z[j:j+1]!='.':
            return False
        value |= ((j-i-1<m)==(z[i]=='+'))
        i = j+1
    return value
count = 0
for m in range(2,7):
    for w in product('[]+-s.',repeat=m):
        z = '+'+''.join(w)+'.'
        if w!=('s',)*m and test(m,z,True):
            assert test(m,z,False)
            count += 1
print('A105',count)
```
