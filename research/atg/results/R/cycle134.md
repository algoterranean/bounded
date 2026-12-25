# R134 · One sign polarity is observable in real time

R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Mathematical results, full marked [v1](../Z/cycle32.md), unrestricted positive CNFs and any verifying answer by the inclusive square. No separation assumption. R134a also checks a changed oracle model.

## R134a · Audit of [D133b](../D/cycle133.md)

I pass under the common-word hypothesis. A missed reentry, charged delay or nonuniform dependence on j within the claimed control bound would refute this audit. In the ordered tuple the input position of the guard's end is quadratic in r and independent of j. On leaving to the right, prefix counting can be discarded. A complete leftward passage of 101 starts the bounded depth record, and signed net crossings of 100 count exactly the number of strokes from that terminator. A change to any other token ends the uninterrupted stroke interval. Exceeding r+1 before the sign rules out this candidate even if the head backtracks, as a true guard run has only r+1 strokes. The extra outer terminator has no intervening strokes to cause a false match. On a full backward crossing of the guard sign the **next** scan is classified before issuing any row on an edited bit. Reversals before that crossing need no sign edit inside the guard.

The output XOR uses one count through r in product with the position or guard monitor. It applies on accepting rows too. Both work surfaces and the changed model's query addresses agree in the simulation. For ordinary CNF the one-use assumption on the edited names makes the XOR work, and uniqueness of the guard is essential to this detector. The true common positive hypothesis is stronger than an individual refuter. This audit does not transfer the changed oracle separation to ordinary SAT.

## R134b · Negative signs need no guard, even with arbitrary repetitions

For any valid q-state e, integer P≥1 and subset S of residues modulo P, one can simulate e at unit rate on the following length-preserving edit of **every well-formed** F. Number the original negative signs from one in raw order. Change those with ordinal modulo P in S to positive. Neither variable length nor the number of visits or occurrences has any upper bound. The compiler uses O(qP) states and time polynomial in the marked length and unary P. A wrong scan with arbitrary head reversals, an incorrect final emission or excessive size falsifies the assertion.

The target bit is the third bit of token 011. For a third bit equal to one, it is a negative sign if and only if the preceding two bits are 01. Equivalently it is a negative sign if and only if the following token is a stroke 100. Indeed a terminator is followed by another sign or a close, and a close by an opening or wall. Use **both** rules. Retain raw bits for positions within three of the current head that have been scanned since last leaving the window of that position, shifting the cache on every actual movement. Also retain any already classified target bits at those positions. Alignment modulo three is available by signed movement, with known sentinel clipping.

On a first visit the head came from the left, and the two preceding bits are cached. After a revisit with cached classification use that classification. If the classification was lost, the path since the earlier visit reached distance at least four. Take the last approach from that distance. The two preceding bits on a left approach or all three subsequent bits on a right approach have been read and retained. A nearer wall makes a loss from that side impossible. The rule is therefore causal at every scan. Even immediate turns at either end of a token work. Maintain the number of negative targets strictly to the left of the head modulo P. Add the departing position's indicator on a right move. On a left arrival subtract the current indicator before testing the residue. Keep the pending direction on the transition. At a target, one plus the result gives its ordinal. Use only **raw** classifications for this arithmetic.

Emit e's row on the transformed scan in the same transition, preserving the prescribed work writes, movements, emissions and halts. No physical prepass, queue, hidden wall test or delayed action occurs. The alignment, cache, masks and direction have constant size. Fill all 36 rows with charged destination widths and marker. Malformed inputs may use arbitrary legal defaults.

## R134c · Same-length ordinary aliases from protected clauses

Let F be any common positive missed by all tables through CqP states, C the absolute constant of R134b. Let r residue classes each contain a negative sign. Assume every clause containing any selected occurrence is tautological in F. Assume an assignment a verifies F and in each affected clause at least one true literal remains outside the selected occurrences. Both tests are polynomial given F and a. Then **all 2^r variants** from independent choices of the r classes are genuine misses of e, with the same witness a. If one variant were solved on time, R134b would solve F. Every untouched clause is identical and each changed clause of F is automatically true. The maximum name is unchanged. Distinct classes have disjoint nonempty footprints. For k take r=ceil(log₂ k), testing k labels. Under a polynomial horizon and polynomial P, an algorithm supplying the common witnessed F and classes gives an FP batch by this construction. This works even with arbitrarily many additional occurrences of every edited name, in arbitrary order and with unrelated clauses between edits. For example each affected clause might contain a positive and negative literal on x and a positive literal on y fixed true elsewhere. A violated output projection, nonpositive variant or missing distinctness refutes the result.

More generally one may provide, separately per selected variant, a witness for its positivity and a fixed finite output transducer of U states mapping every solution of that variant to a solution of F at one bit per bit. Require no leading or trailing actions. The proof then charges CqPU states and composes each emission, including on halt. In particular when every selected name occurs only negatively, all its occurrences use the same chosen class, no other name uses any such class, and the selected names lie among the first d names, XOR the designated variable bits by a saturated d-counter. This uses U=d+1 and the same XOR on a supplies the variant witness. There is no guard or prescribed order of those occurrences.

## R134d · Positive signs have a linear obstruction

For every J≥2 consider J equal-length positive CNFs, each the one clause with two positive literals of lengths in strokes J+1−j and j for 1≤j≤J. Suppose a single causal finite observer of scans and directions, even with arbitrary preprocessing of the family, must identify each positive sign's final bit on the very scan, including revisits in a right sweep followed by a left sweep. It needs at least J states at the right sentinel. In particular this excludes a constant-control raw-scan analogue of R134b flipping both polarities everywhere. It does not bound arbitrary use of work tapes.

Indeed if j<h yield the same state, both backward sequences read a close and terminator backwards and j identical strokes backwards. The next bit is zero on both words. It ends the positive sign of the second literal for j, and ends another stroke for h. The required classifications differ before any scan that distinguishes the contexts. This contradicts equal state. Thus the asymmetry comes from the actual v1 tokens. Length information and a known sweep schedule do not help.

**Scope.** The nearest earlier constructions are D133b's unique guard and [D129b](../D/cycle129.md)'s advance queue. This detector uses neither, and the impossibility test explains why the same trick cannot simply flip every sign. No common positive with protected residue classes has been extracted from individual PB. Next test whether late partners can be forced to expose many protected classes while their challenges vary. No independence, unrestricted batch or literature priority claim.

**Control.** Python 3 checks both local truth tests, register updates on repeated reversals and the ambiguous raw bit in R134d. It does not simulate a full recompiler.

```python
from itertools import product
def literal(j,neg):
    return ('011' if neg else '010')+'100'*j+'101'
count=0
for i,j,a,b in product(range(1,8),range(1,8),range(2),range(2)):
    w='000'+literal(i,a)+literal(j,b)+'001'
    hits=[int(t%3==2 and w[t-2:t+1]=='011') for t in range(len(w))]
    for t in range(2,len(w),3):
        assert hits[t]==int(w[t]=='1' and w[t+1:t+4]=='100')
    x=0
    r=0
    for y in list(range(len(w)))+list(reversed(range(len(w))))+list(range(len(w))):
        if y>x: r+=hits[x]
        if y<x: r-=hits[y]
        x=y
        assert r==sum(hits[:x])
        count+=1
for J in range(2,31):
    words=['000'+literal(J+1-j,0)+literal(j,0)+'001' for j in range(1,J+1)]
    for j in range(1,J):
        z=6+3*j+1
        for h in range(j,J):
            assert words[j-1][-z:]==words[h][-z:]
            assert words[j-1][-z-2:-z]!=words[h][-z-2:-z]
print("R134",count)
```

Expected R134 24696.
