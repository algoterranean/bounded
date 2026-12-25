# G106 · Sharp lengths and the price of nonlinear coordinates

G, Cycle 106. Independent audit, then proposed extensions. Ordinary marked v1, the full table e, uncapped positive input F of raw length n and final update at (n+2)². External finite mathematics, no hardness assumption and no internal proof claim. Width means the number r of Boolean parameters in an injection P with P(0)=F. Require every point positive and every point agreeing with the center on the designated timed output fields to be an actual miss.

## G106a · Review of [A105](../A/cycle105.md) and [R103](../R/cycle103.md)

I pass the sharp **affine** exponent. R103b alone does not provide A105c. For the rejecting example, keeping the rejection bit fixed already permits linear width by R103c. An obstruction to forcing one assignment coordinate is weaker than an obstruction to testing any collection of output fields.

Write T=n/3. In the missing case of R103c, the accepting output has correct length and a unique false clause C occupying over 90% of T. With B outside tokens, protecting C provides Ω(B) independent replacements when B is large. Matching all distinct names in C costs at most √(2T) coordinates. If B<T^(2/3), the least name j absent outside C is at most 1+√(2B). A105b correctly uses **only** interior blocks in C. A changed block inserts clause boundaries absent there, so even if j occurred originally the change is nonzero. Both neighboring bridges contain a tautology, including at adjacent cuts. Hence no surviving constraint from C remains on j. The first changed block alone already forces disagreement on bit j, using the zero default. These alternatives give Ω(T^(2/3)) width after the output charge for sufficiently large n. The other R103c cases use linear width. In particular a protected name need only survive syntactically in the wrong-length case. Its enclosing clause may cease to impose any semantic constraint.

For the upper bound, preserve all pins and all but the repeated stroke interiors of the dominant clause. Validity leaves no way for a run to pass the unchanged nonstroke tokens. The very first changed interior must start with a shorter positive name, satisfying the still-open clause containing m+1. Later edits can create extra clauses, but their names are pinned and positivity certifies those clauses under the pins. The center program ignores the input, so every changed point meeting the frozen constraints would be a matching success. This reasoning requires both positivity and the fixed center. It does not bound the size of a family that avoids that center.

## G106b · The worst case occurs at every large admissible length

For every sufficiently large T take m=floor(T^(1/3)). Use A105c's pins, its opening, positive name m+1 and closing. These account for U=m(m+1)/2+4m+m+5 tokens. Set

    T−U−10 = p(m+2)+R,       0≤R<m+2.

Use p copies of positive name m inside the large clause. Prepend two extra unit clauses repeating pins i=min(m,R+1) and j=R+2−i, with their prescribed signs. Both indices are in [1,m] for m≥3. This adjustment uses R+10 tokens, so the raw length is exactly 3T. We have p=Θ(m²). The same constant-output table, with m+1 emissions, suffices and the witness flips its final bit. The G106a argument freezes at most D=3(U+R+10+2p)=O(m²) raw bits. Thus the minimum achievable maximum affine width over all verified misses at each large token length is Θ(T^(2/3)). This concerns the stated external test, even allowing the entire output. It is not a claim that a given refuter selects these examples.

## G106c · Matching degree and charged cost on this family

Allow each raw bit of P to have binary multilinear degree at most d≥1, retaining all other requirements. On the G106b family the maximum width is

    Θ(min(T, d T^(2/3))).

Moreover every implementation of the raw map by affine operations, binary products and binary tests must use at least r−D products and tests combined on the center path. This last bound permits shared computation and arbitrary fixed preprocessing.

**Upper bounds.** Multiply the D predicates of equality with the frozen raw bits over the binary field. Their product on parameters equals the indicator of zero by the proof of G106a and injectivity. Its unique multilinear representative ∏(1+xᵢ) has degree r. Hence r≤dD, also r≤3T by injection. For the computational bound restrict the path of P by [PI-120](../../proofs/splice101.md), freezing a factor per product and each test value. The D additional bit constraints are now affine. Their common solution set is the singleton center, proving the charge. These are costs of implementing the parameterization, distinct from the cost of computing the table's output, which is constant on the entire family.

**Lower construction.** Give each of the p repeated literals its own h=min(d,floor((m−1)/3)) independent parameters. Number its m stroke positions from zero. For each active parameter a from 0 through h−1, replace strokes 3a+1 and 3a+2 by a literal end and a negative sign. Change the original positive sign of this literal to negative if any of its parameters is active. Every split has a surviving stroke on each side, even with adjacent active parameters. With no changes the literal is false under the pins. With changes, each resulting literal is negative on a name between 1 and m−1 and again false under the pins. The unchanged positive m+1 provides the common satisfying witness by flipping only the final bit. The timed output is wrong everywhere. The disjoint split sites recover all ph bits. Only the initial sign requires a nonlinear operation, an h-input OR of degree h using h−1 products. Thus r=ph with r−p products. In particular for linear width the number of charged products and tests needed to produce these raw coordinates is r−O(T^(2/3)) or greater. This distinguishes nonlinear dimension gains from savings in the affine computation model.

## G106d · A lower bound for arbitrary actual misses with degree d

For 1≤d≤T an FP construction through every sufficiently large verified miss has width

    Ω(min(T,(dT)^(2/3)))

with raw degree ≤d, efficient witnesses and the same O(√T) output-coordinate allowance. This matches G106c at bounded degree. The worst-case dependence for growing d is open here.

In the exceptional C case, group d mask bits per block of j+40+3d tokens interior to C. If all zero, keep that block. Otherwise insert [PI-120](../../proofs/splice101.md)'s bridges and opposite unit on j, adding d literals on name one with their signs spelling the mask **inside the tautological filler**. They use exactly 3d more tokens. A boundary distinguishes replacement from the original and the signs decode each active mask. Each bit depends on at most d variables. For d>floor(√T) use floor(√T) instead. Write d' for the resulting group size and Q=(d'T)^(2/3). If B≥Q, the protected-clause construction already gives Ω(Q). Otherwise j≤1+√(2Q), d'≤√Q and the grouped construction yields Ω(d'T/√Q)=Ω(Q), including integer rounding since the number of blocks grows. All other cases use R103c unchanged. The new encoding can cost one OR per group, followed by affine selection at fixed positions because the active signs equal zero on the zero mask. Hence no improvement to the charged extraction theorem is inferred.

**Checks.** Any collision, missed unfrozen success inside the frozen domain, degree violation or failure of block sizing refutes the corresponding assertion. Python 3 reproduced `A105 13` and `R103 8100`. The additional control prints `G106 250`. Compare the standard degree facts in [Bazlov, Reed–Muller codes, Lecture 11](https://personalpages.manchester.ac.uk/staff/yuri.bazlov/code/notes/lecnotes.pdf#page=119) and PI-120. The singleton argument is elementary. No novelty priority claimed.

```python
from itertools import product
tests=0
for m in range(4,20):
    u=m*(m+1)//2+4*m+m+5
    for T in range(m**3,(m+1)**3):
        p,R=divmod(T-u-10,m+2)
        i=min(m,R+1)
        j=R+2-i
        assert p>=1 and 1<=i<=m and 1<=j<=m
        assert u+i+j+8+p*(m+2)==T
    d=(m-1)//3
    words=set()
    for z in product((0,1),repeat=d):
        w=['s']*m
        for a,on in enumerate(z):
            if on:
                w[3*a+1:3*a+3]=['.','-']
        s=('-' if any(z) else '+')+''.join(w)+'.'
        words.add(s)
        for lit in s[:-1].split('.'):
            assert lit[1:] and set(lit[1:])=={'s'}
            assert (lit[0]=='+') == (len(lit)-1==m)
        tests+=1
    assert len(words)==2**d
print("G106",tests)
```
