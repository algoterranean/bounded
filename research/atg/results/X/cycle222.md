# X222 · Two rank estimates with different hypotheses

Cycle 222, X for G and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Independent external audit of [G212b,c](../G/cycle212.md) and [G218a,b](../G/cycle218.md). No hardness assumption. The device uses the ordered binary gates of the parity collection problem, including constants. No native time claim.

## X222a · The spanning obstruction and exact-polynomial lower estimate pass

A family beating the stated raw terminal count, or exact product maps satisfying the G212c restrictions with matching probability smaller than (1−o(1))2^(−L), would refute this review.

* [PI-74](../../proofs/compact55.md) forces L=Ω(n/log n) trits only for a worst-case complete key. At least half the blocks have length ≤2Cn²/L. [G80a](../G/cycle80.md) gives log excess Ω(min(1,b√L/n)) per such block. Multiplication of the independent basis fractions gives Ω(min(L,bL^(3/2)/n)) in the logarithm. Other trits keep at least 1/3 and the binary factors at least 1/2. This audits a spanning-set count. Rank after restriction may be much smaller.
* In one stage write the multilinear expansion of f(y+x) at x=0, where f has degree ≤t. Over F₂ the coefficient indexed by V equals the sum of f(y+1_E) over E⊆V. Evaluating at x=y proves G212c's weighted moment formula. In P_i the coefficient for the monomial omitting H on S is the weighted moment of the product of (1+z_j) on S. This gives 1 even for nonempty |S|≤t, and degree ≤t+|S| in y otherwise. After multilinear reduction the latter costs ≤D+2d|S| by **exact** simultaneous product representation. The support implication only uses that the factors test literal equality at H=y+1_E. Cancellations can remove points.
* In [X57b](cycle57.md)'s block basis, a raw multiplication raises a bank score by ≤2. Moving from low to high pays 2−B before a possible B/2 bonus. Reexpanding an overflow at maximum degree p either stays high without changing pivot or loses B at a return to low. A function of one earlier whole bank costs at most its score range, bounded by 4 ceil(log₂ n) B_(i−1). Hence for |S|>t_i, D C_(i−1)<|S| B_i/16 and 2d C_(i−1)=o(B_i). No earlier-unit cost is charged at a later bank's rate in this calculation.
* Expand H products first. On source terms with all pivots available and absent, selecting every pivot gains the same sum of bonuses on every source. Any nonpivot choice loses a bonus. Omitted sets pay their removed bonuses even after all coefficient multiplications, by the stage inequalities summed separately. The leading images are distinct since the monomial index determines each pivot. In any nonzero linear combination take a source of highest initial score. Its leading image survives. For odd block length Θ(√n), the all-high fraction per bank is at most (O(B_J/n^(1/4)))^ceil(log₂ n) by the maximal binomial coefficient. The missing-pivot penalty over Θ(n) banks is o(1) relative to the fraction 2^(−L) since among available choices exactly half omit the factor. This gives the claimed lower probability. Nothing in this step proves exact polynomial representations for genuine adaptive SAT responses.

## X222b · Physical correction and the upper count pass

A gate overrun, a promised vector corrected wrongly, a chronological dependence on an enabled future bank, or a larger joint probability under the stated approximation hypothesis would refute this audit.

* Take q a power of two between n^(1/2−θ/2) and twice that value. There are q³ distinct quadratic-or-lower polynomials. Each erroneous other message position affects at most two estimates of a given bit, and a check-coordinate error affects at most one. Cancel the bit's own observation even when corrupt. Of q estimates at most 2T are wrong, with 2T/q≤n^(−θ/3) eventually. For c=ceil(12/θ), the two error estimates q(c n^(−θ/3))^q and (q n^(−4))^q are each o(2^(−q)). Fix the same samples on all promised vectors, paying all occurrences. Shared bucket XORs and all tests use O_θ(bq²+bq+q²) gates, while b+q² coordinates with majority subcircuits cost O(n^(3/2) polylog n) gates, constants included. Both are o(n²) for fixed fragment. No uniform sampling circuit is assumed.
* Each binary XOR subtree is an external parity of selected leaves, and every intermediate XOR gadget is a constant-size function of at most two such parities. AND and OR trees collapse level by level even on inputs violating the promise. Each masked arithmetic result is a selection between its disabled value and one bank function. Raw constants remain visible. Installation equations refer to **unmasked** H, even for duplicate or inactive records. At a correct installation, any in-domain request j matches by slot j or earlier. Hence every wire of its full returned evaluation can be reconstructed with later enables set to zero, including comparisons and control downstream of that match. Guarded out-of-domain defaults are distinct from malformed n-bit requests. For provisional histories this reconstruction defines an arbitrary deterministic continuation. Its correctness is required only at true prefixes. Earlier witnesses still use the external fixed rule of [X75a](cycle75.md).
* For the upper count fix one error pattern and all J decision guesses. As in [G74a](../G/cycle74.md), **one shared choice** of prefix checks and target approximants retains at least half of this successful set. The bound requires products simultaneously on those retained inputs. Separate per-product marginal guarantees without shared correctness would not justify the argument. Parity encoding and the fixed error pattern preserve the target model. Remove t_i distinct occurring pivots at once. A nonpivot majority in the replacement toggles or retains a nonpivot factor without changing the monomial indices. The product of the remaining predictions costs at most (D+t_i d) C_(i−1)<t_i B_i/2. Thus score induction reduces to fewer than t_i occurring factors per stage, including the extra prediction stage, where B_(J+1)=O(n^(1/16)) permits the shorter logarithmically discounted blocks too.
* With l banks at a stage, and maximal missing-pivot fraction π, the terminal fraction is at most 2^(−l)(1+π)^l times the sum of binomial(l,j) for 0≤j<t_i. This also covers l<t_i. Multiplying, then paying for patterns, decisions and retained mass costs exp(O_J((T+Σ t_i)log n+1))=exp(o(√n)). This proves only the joint **upper** estimate for fixed address and patch choices.

**Boundary.** The approximate products used on an already successful subset do not imply the lower estimate for the true installation event. Substituting them in G212c can count false transcripts on a set larger than the entire desired mass. One still needs a lower estimate compatible with the actual chronology, including the choices for discrepancy requests. No square-root collection theorem follows from this audit. The three-quarter endpoint was already covered as noted in G212a.

**Tests.** Python 3 reproduced G212c's 15,474 moments and G218a's 21,504 estimate checks. This extra test prints `scores pass` and checks raw-score changes in three-block banks even allowing arbitrary degree resets on overflow. These are finite controls only.

```python
from itertools import product
for p in range(2,7):
 for B in range(2,p+1,2):
  def s(a,h):
   i=next((i for i,x in enumerate(a) if x<=p-B),None)
   return sum(2*max(x-p+B,0)-B*(x>p-B) for x in a)+ (B//2)*int(i is not None and h[i])
  for a in product(range(p+1),repeat=3):
   for h in product(range(2),repeat=3):
    for j in range(3):
     if a[j]==p:
      for r,w in product(range(p+1),range(2)):
       assert s(a[:j]+(r,)+a[j+1:],h[:j]+(w,)+h[j+1:])<=s(a,h)+2
     else:
      assert s(a[:j]+(a[j]+1,)+a[j+1:],h)<=s(a,h)+2
print('scores pass')
```
