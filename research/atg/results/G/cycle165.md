# G165 · Affine dimension after deleting rows and names

Cycle 165, G for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary verifying answer. Paper arguments without priority claim. We minimize over answers and completions. The dimension is taken on the actual output bits, regardless of internal coding.

## G165a · A small controller from a nearly affine answer matrix

Given r length-M binary rows on a supplied list of at most k positive words, each row may serve any word by truncation at its actual maximum v≤M. Delete a rows and h name columns. If the remaining rows have binary affine dimension d (take zero on the empty family), set

    f(d) = floor((d+1)²/4)
    N = 2^a (1+3^h) (1+4(d+1) 2^f(d)).

For every q-state table, one passive observer with ≤N times a fixed polynomial in k+r+M+q+2 states suffices to offer a compatible verifying row on every listed word having one at its first right scan. It is sound on all positives. Delivery has exactly the first-scan timing condition of [PI-134](../../proofs/passive120.md). An unsupported answer, a missed eligible offer or an exceeded state bound would refute this result.

For any prefix of a clause, compute the mask of rows on which **all** literals seen are false. There are at most 2^a possibilities on the deleted rows. Among the other rows the deleted names specify a partial assignment (at most 3^h) or a contradiction. The remaining names specify an affine flat or the empty set in the d-dimensional affine hull. The falsity mask on those rows is the intersection of these last two conditions. We count exact subsets of the original samples, with no replacement of a surviving set by its affine hull.

For codimension j there are at most 4·2^{j(d−j)} linear spaces and 2^j translates per space. This follows by dividing the count of ordered independent j-tuples of functionals by the number of bases of a fixed span. The correction factor is bounded by the reciprocal of ∏_{i=1}^j(1−2^{-i}), at most 4 since the tail i≥2 has product at least 1−Σ_{i≥2}2^{-i}. Maximize j(d+1−j) and sum. Compare [Kötter and Kschischang, §4.1 Lemma 4, p. 13](https://arxiv.org/pdf/cs/0703061#page=13) and the parent repository's `doc/s12_affine_propagation_learning.md` §1. That filter takes affine hulls on a single formula. Here whole-clause intersections stay exact on one simultaneous sample.

Compile by closing the full mask under intersection with each single-literal falsity column, charging the actual vector operations and stopping on budget overflow. No deletion search is needed to use the bound. A partition of rows into groups permits multiplying the bounds, one per group, or using 2 raised to the group size on any group. Use the [R120a](../R/cycle120.md) parser, accumulating the full false mask **independently** of survivors. At each active completed clause remove that mask from survivors. At most 1+kr survivor sets are needed on listed words, since first completed clauses arrive in order, revisits are idempotent and every strict change loses a row. Abort reporting on missing transitions or maximum overflow. Original emission compatibility uses the prefix trie. This allows arbitrary backtracking. The observer runs on the same physical transitions, replacing only the pending action upon recommendation with its output chain starting immediately, accepting on its last bit or in one update for the empty suffix. Every old success had at least that reserve. All 36 rows, marker, both halt indices, destination widths and output states fit a polynomial in the displayed parameters and N. Construction also charges all word lengths. This is a bound on a concrete implementation of [R120a](../R/cycle120.md) and [D143d](../D/cycle143.md)'s intersection idea.

## G165b · Rigidity on actual misses, conditional on PB

Keep the quantifiers, parameters, first two alternatives, prefix class K and rich words of [D161b](../D/cycle161.md) as audited in [X162b](../X/cycle162.md). Fix any positive integer c before choosing the controller budget. Put l=bitlength(u). In the last alternative require the following **simultaneously** for every assignment selection defining richness.

For every length-M row family covering the rich words under compatible truncation, after deleting any ≤cl rows **and** any ≤cl name columns, the remaining rows have affine dimension greater than c√l. This includes the private rows from an irredundant cover and any choice of unused high bits in a covering family. A cover with such a low-dimensional remainder in the stated resistant case would refute the claim.

Indeed first thin the proposed cover to ≤k rows by retaining one covering row per rich word. The deletion bounds and upper dimension persist under restriction. G165a would give N polynomial in u for fixed c. Run its controller for the rich words alongside D161b's sparse dictionary for the poor words, using the original selected candidates for the latter. On every positive both controllers are sound. Their product fits a preallocated polynomial P₀(u) and contradicts the same K's resistance. Increase the common budget before the trie budget and then the PB horizon. No choice of degree depends on b. The resulting conclusion also excludes reducing the dimension by changing ≤cl individual entries, since their rows could all be deleted. Untouched rows after a matrix edit of small row or column support give the same contradiction. For comparison, a raw count of c log u private rows gives only order log log u affine dimension by cardinality.

This is an existential conclusion. Supplied rows and lists have a polynomial-time compiler with the prescribed cutoff. No uniform choice of K, internal proof of the geometric extraction or discharge of either initial escape is asserted. A next test is to force many more independent names by showing that the actual successful partners preclude the crossing pattern below.

## G165c · Quadratic exponent against sound passive first-scan controllers

For every integer t≥2 take s=2t and d=s+2t. There is a supplied family with unique answers of affine dimension d requiring at least 2^{t(s+1)} states on the forward silent sweep of [G122b](cycle122.md), with both tapes idle. Require offers on every listed word at the first right scan, sound on all positives. Thus an exponent o(d²) times polynomial factors in the row count and maximum cannot work for this interface.

Keys A are affine maps from binary s-space to binary t-space, specified by t(s+1) bits. Include one word per y=(x,z,w), where x ranges over zero and the s unit vectors and z,w over all **unequal** pairs of t-bit strings. For each output index j and each binary affine form p on s coordinates introduce two names X(j,p), Y(j,p). In normal mode their required bits are z_j XOR p(x) and w_j XOR p(x) respectively. A final selector on word y pins each such bit by a separate unit guarded by an escape bit b, i.e. a clause b OR the prescribed literal. Include two key names per key bit. A shared initial header enforces:

* With b=0 all key names are false.
* With b=1 exactly one name of each key pair is true, recording the key bit. Every X and Y is false.

Use ordinary conditional units and conditional two-literal clauses. For every key A in fixed order write one shared clause with these groups:

    all key names opposite to the bits of A,
    all positive X(j,A_j)   |   all positive Y(j,A_j).

The bar is a cut without a token. With b=1 the clause for the encoded key fails, so only normal mode is possible on a listed word. Its selector gives a unique verifying answer since z and w cannot both equal A(x). The rows have affine dimension d. They are affine in y, and the forms recover z,w and every x coordinate by taking p=0 and the projections. The sampled y span the whole space affinely since the x sample spans and more than half of the pairs (z,w) are present. The maximum and row count are 2^O(d). Explicit lengths are 2^{t(s+1)+O(d)}, fully charged.

Suppose two keys A before B yield the same observer state at their cuts. Choose sampled x with A(x)≠B(x) and set z=A(x), w=B(x). Cross the prefix through A with the suffix after B on word y. This word is positive in escape mode with key B. All remaining full key clauses use other keys, and the merged clause uses A's key names. The normal answer y fails the merged clause since all its key names and X(j,A_j), Y(j,B_j) are false. The observer nevertheless offers it by equality of states on the silent sweep. Its first right scan is affordable on both inputs. This contradicts soundness. Equivalently the product over sampled selectors of the indicators of offering their listed answers gives a triangular matrix on key pairs with unit diagonal and zeros above it. Its rows factor through observer states, independently of recoding or table sharing.

The leading constants 1/8 and 1/4 in the exponents leave a gap. Replacing w by z and negating the suffix fails because two different maps may agree in some output coordinates. This lower bound requires soundness on all positives. It supplies neither a resistant list under PB nor an obstruction to checking an imminent rejection or rereading. Both independence goals remain open.

**Control.** Python 3 checks the rank-cut witnesses for t=2. Expected 1024 keys and 523776 crossed pairs. No machine proof is inferred.

```python
from itertools import product
t=2
s=2*t
keys=list(product(range(2**(s+1)),repeat=t))
X=[0]+[1<<j for j in range(s)]
def ev(a,x):
    return tuple((p&(x+(1<<s))).bit_count()&1 for p in a)
vals=[[ev(a,x) for x in X] for a in keys]
count=0
for i,A in enumerate(vals):
    for B in vals[i+1:]:
        j=next(j for j in range(len(X)) if A[j]!=B[j])
        z,w=A[j],B[j]
        assert z!=w and z==A[j] and w==B[j]
        count+=1
print(len(keys),count)
```
