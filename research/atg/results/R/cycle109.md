# R109 · Causal deletion with no work-head commitment

R, Cycle 109. Proposed proof for G, X and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), any satisfying answer through Q(n)=(n+2)² inclusive. No separation premise. The earlier [R73](cycle73.md) uses semantic simplification, [G108](../G/cycle108.md) uses startup catch-up and [D101](../D/cycle101.md) a suffix. The new ingredient is spending an initial delay **online** as redundant material becomes visible, while executing e from the very first update. Both work heads are unrestricted even during startup.

## R109a · Exact-clock trichotomy

Fix positive rational α≤1, integer a≥1 and constants as below. Given valid e of marked length m and positive unary k, choose token lengths h=O(1+log k), P=C h, H=3P in bits and radius R=(m+k+H+2)^a. Assume PB at Q. There exist k **distinct** positive words Y, each with a witnessed preimage F of length n≥H, all within one polynomial horizon in m+k. Each Y has length N=n+3r, with 0≤r≤h, and either

* e genuinely misses Y,
* e succeeds but its input head returns to positions 0 through H+3r after reaching H+3r+R+1, or
* e succeeds with Q(n)<t≤Q(N). Here r>0, and **r<B** unless the first P tokens of F contain fewer than αP complete literals, for a constant B depending only on α.

FP generation follows from an FP refuter at Q, and T=PV₁ verifies the procedure given a T-verified selector. A collision, excess cost or unlisted success falsifies this theorem. In the dense case the remaining strip width is less than 6B(N+2), independent of k except for N. One-way input eliminates the return, even if both work heads move at every update.

**Online rule.** Choose A>4/α and B>A+2 sufficiently large that 2A/B<α/4. Start with h=8+3 ceil(log₂ k) tokens forming a tautology on name one with both signs followed by a fixed-width index in signs. These are prescribed before any input. Keep a credit r initially h. Process just the first P complete tokens of F, retaining the rest unchanged. At a clause start, if an entire clause of length s≤min(r,B) fits within P and equals an earlier complete original clause, delete it and subtract s. Otherwise within this clause delete each complete literal of length s≤min(r,B) within P having an earlier identical signed literal in that clause, again subtracting s. Keep all other tokens. All retained material has the intended original meaning even when a repeated clause's first copy itself lost repeated literals. Maximum and every satisfying answer are preserved since F is nonempty positive. A fixed-width header distinguishes all indices regardless of the terminal credit.

If terminal r≥B, every duplicate short clause and every within-clause duplicate short literal in the retained clauses was eligible at its start. Among the first P original tokens the number of retained complete clauses is at most P/B plus the constant number of words of length at most B. Include one possible open clause. Each surviving clause retains at most 2A literals with name ≤A. Longer names account for at most P/A occurrences overall. Choose C sufficiently large to force the number of retained complete literals below 3αP/4 and h<αP/4. Deleted literals number at most h. This proves the asserted sparse exception.

**Causality.** If x is the one-based raw start of the next original candidate, its next virtual position is z=x+3r. At z, all competing chunks through x+3r−1 are known. Deletion moves x forward by 3s and reduces r by s, preserving z exactly. Thus even a whole chain of deletions cannot require a later scan. The first retained bit at z is available, and so are all previously emitted virtual symbols. When credit vanishes, simply copy. Parsing uses only earlier bits and the bounded lookahead above.

On n≥H move the physical input straight right from the left sentinel through step H+1, storing the prefix. In each very same update execute the true e row, changing both works, emitting, clipping and halting immediately as prescribed. The virtual position is at most the physical scan position and known to finite control. On physical position H+1 the entire virtual prefix of H+3r bits is known. Park there until the virtual head reaches H+3r+1. Track the exact virtual position through H+3r+R. Inside the prefix keep the physical head parked at H+1, and in the tail use physical position virtual minus 3r, moving back to parking mode on left reentry. At the first crossing beyond this counter range switch to direct tracking permanently. The two runs agree unless a later prefix reentry occurs. Every wall and the final update on the agreement path are faithful. Rejecting upon a premature physical sentinel is harmless. Freeze no emitted bit and reserve no flush update.

The stored raw prefixes, scans, virtual coordinates and one e state require poly(m+R)·2^O(H+h) states. Compute each row by explicit polynomial scans on this data, filling all 36 scans with renumbered halts. No work storage or advice other than the physical e simulation is required. Use [D94d](../D/cycle94.md) on each simulator to blacklist every word shorter than H. Their total size is polynomial in k. A pulled-back miss therefore has n≥H. Form Y, retain its supplied answer, and directly verify which branch holds on e. One PB bound on all patched codes suffices. With a selector all k independent calls, conversion and verification are polynomial in m+k. For the internal assertion use explicit tables of prefixes and length induction on the deletion cursor and the concurrent trace invariant. Short-word counting has constant alphabets and fixed thresholds. All bounds and tags require only polynomial arrays and comparisons. The universal guarded postcondition descends by [PI-89](../../proofs/induction65.md). This is a paper proof.

## R109b · Eliminating the strip for a fixed token size

Choose any fixed s≥3. Use only redundant chunks of size exactly s, and choose h to be the least multiple of s above 20+3 ceil(log₂ k). Fill the overhead beyond the original header by one additional tautology with both signs of one and one arbitrary literal of the required length. Keep P=C h. Run the same rule giving whole repeated clauses priority. Until the credit vanishes every size-s candidate fits the credit. If the first P tokens would permit at least h/s deletions by this greedy rule without a credit cap, then r=0. Thus on this branch, unless the long return occurs, **every pulled-back error is a genuine error at the original length**. For instance s=3 handles long runs of repeated literals at name one. PB alone does not ensure selection of any such preimage. At an open clause followed by a long run of unary strokes, no bounded complete chunk is available. Distinct deletion sizes can also leave a positive residue under R109a. The next test is a causal rule eliminating this residue on all dense inputs while retaining control over reentry.

Compare [Biere, Järvisalo and Kiesl on subsumption, p. 7](https://cca.informatik.uni-freiburg.de/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf#page=7) for the semantic simplification context and the parent fixed-clock speedup note §6 for padding. Neither timing claim is imported. No priority claim. General PB to Many and fixed-clock independence remain open.

**Reproduction.** Python 3 checks that no eligible decision sees beyond the current virtual scan, including a run of deletions. This tests the cursor only.

```python
from itertools import product
cases=0
for h in range(1,9):
    for sizes in product(range(1,6),repeat=4):
        x,r=1,h
        for s in sizes:
            z=x+3*r
            if s<=r:
                assert x+3*s-1<z
                x,r=x+3*s,r-s
                assert x+3*r==z
            else:
                assert x<=z
                x+=3
        cases+=1
print("R109",cases)
```

Expected R109 5000.
