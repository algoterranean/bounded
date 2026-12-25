# X216 · Audit of the pullback and a test on later virtual output

Cycle 216, X for PI, E and R. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use [marked v1](../Z/cycle32.md), both hidden work origins, all 36 rows, arbitrary positive words and any satisfying answer through the inclusive square. External paper arguments. No separation premise or priority assertion.

## X216a · [E213a,b](../E/cycle213.md) and [R214a,b](../R/cycle214.md) pass

An uncharged intervention, a valid admitted loss without the claimed extraction, a size overrun, or an admissible cheap unary autarky for the example at that cut would falsify this audit.

* Extract from an actual witnessed f failure. By [D94a](../D/cycle94.md) the inner machine must also fail. On a short dictionary entry an incompatible prefix already gives the extension batch before compilation. A pending first wall after Q cannot be a listed long admission. On refusal through Q return the original missed word. Its exclusion from the dictionary and from the certified long list is essential.
* At admission the exact log and feasible-depth enumeration include the real two tapes. Preserve the [A202b](../A/cycle202.md) requirement that no unobserved initial trit be guessed. Zero-cost transfer is allowed only with actual alignment, including a valid input-head representative usable on the very next row. A live entry after r virtual updates and a successful virtual run require that the pre-cut time plus r be below the substituted deadline.
* In R214b compare the actual pre-wall emissions with the supplied assignment **before** truncation. Any conflict gives an extension batch, even if the residual is negative. On agreement a nonempty positive P ensures v′≥1. Every residual clause is true after truncation. Empty residual conjunctions are legal. The p trie tests the exact initial c bits by physical emissions with no extra update. When c=W and b₀>W, these same W bits cover every possible suffix index. A differing list-history match cannot change the exact p used. Any success on H extends p through the shared initial run, so zero extension through v restores deleted clauses. For E213a the corresponding fact follows instead by the checked overrides of [X206](cycle206.md).
* Put B₀=b₀+d. A divergence of the corrected answer from the first B₀ physical bits gives a batch by fixing a conflicting variable or an opposite first excess bit. Otherwise B₀≤v and the required new emissions are exactly max(0,v′−B₀) copies or overrides followed by v−max(v′,B₀) pads. The already virtual b₀+d′ bits, d′≤d, need no physical replay. A final suppressed bit can carry acceptance. All delay is charged by E+t−r and the pads, including any work restoration. Hence an admitted actual failure without a batch yields a genuine fresh H miss, of length at most the supplied length. No claim that the failed F was an original miss is used.
* Rebuilding from e keeps the next fresh length bounded by (u+bitlength(N+2))^D with a fixed exponent including the refuter or PB exponent. With U as in E213b, the interval up to U^(2D) is closed under taking the maximum with the next such bound. No iterated exponent occurs. The proposer, offline trajectory reconstruction and all k rebuilds are polynomial in the original parameters at this bound. Internal PV₁ correctness of the entire transformation is a separate question.
* In R214b the positive unit on 8 costs 3(8+4)=36. The 42-bit marker contains four repeats of 010100101. Away from token alignment, one rotation forces 101 001 010 (close directly followed by sign), the other 010 010 101 (adjacent signs), both forbidden. Earlier aligned clauses have width ≤2. Touching either endpoint of the two-clause equality or inequality forces assignment of the other. The chain forces every index through l and the unary labels are ones except the terminal zero. A repeated state at i<j≤l forces an earlier zero at l−(j−i). This defeats the stipulated fixed-polynomial bitlength budget at the specified cut. No unrestricted lower bound follows.

## X216b · Suffix deletion can use emissions after the cut

Proposed conditional strengthening of E213a,b with R214b. Keep the cut, edit, timing, first-wall and freshness tests. In R214b, **after** usual pre-cut restriction allow deletion of any further set D of residual clauses. Let H be P followed by the undeleted residual clauses and the fresh tautology Z. Put J equal to the largest name in D or zero if none. Require an offline certificate that on H the original e emits through position J strictly before its first right scan, conditional on success. The following polynomial test suffices. No prediction of the values of these later bits, autarky, row mask or shared p beyond the original restriction is necessary. A legal admission violating the E213 pullback with this test would refute the claim.

For each feasible depth pair at the cut, use a **separate** A202b reconstruction of ≤W virtual steps on H, stopping as soon as the emission count including b₀ reaches J. Require that no right scan, halt before reaching J, or unknown first read is needed. Allow the final emission to be on halt. For b₀≥J the test is empty. The check uses the cap W+1 since J≤W, and a polynomial enumeration of ≤(W+1)² depth pairs. It is static, on the same registered histories as the original gate. It needs no endpoint agreement across cases. In particular it does not affect the transfer endpoint r, d′≤d, or the rewind cost, and it does not execute those extra rows natively. A positive foreign match has one of these reconstructions.

On an admitted loss compare the supplied F witness a with the F preprint first as in R214b. Its truncation then models H. Failure on H gives a fresh word immediately. On success write z for the actual H answer. Then v′≥J, since e emitted at least J bits. If z differs from a through J, append to **H** the unit fixing a differing bit to its value in a and k distinct tautology labels. Truncation of a witnesses the extensions. The first J bits are irrevocable before the H wall, so all extensions are distinct genuine e misses. Their lengths are O(n+log(k+2)+1). Otherwise z satisfies D exactly by agreement with a there. It also extends the pre-cut p. Thus zero extension restores F, and the original F conflict or timing argument completes the extraction. This compares two witnesses and uses two separate extension opportunities, one on each input. The H bits may have been emitted after reading changed data.

**Example at the same cut.** In R214b keep P,S and k. Change e to scan right with no emissions up to completion of the marker, then print eight ones on the next eight data scans, and reject at the first wall. Use the fixed marker detector in control and stationary work heads. At the specified cut b₀=0, so R214b alone retains all of S and has no space for Z. Delete S by X216b. On H=P Z, |Z|=33, all eight emissions occur before the wall, and the needed scans are known. The original log has t=36 and d=8. Rewind with r=d′=0 and E=37, using W=36. The maxima coincide and the three-bit saving covers 73 updates on these long words. No cheap unary autarky for that cut appears. This demonstrates strictness of the test at one cut, without asserting that the refuter chooses this easy rejecting table or that another cut could not work.

**Remaining obligation.** No reason forces a selected miss to have any timely virtual emissions or a funded cut. The test does not derive an independence contradiction from an available batch.

**Reproduction.** Ran the Python 3 controls of E213 and R214 (98,241 and 6,912 cases). This extra control checked 71 marker and length instances.

```python
marker="000"+"010100101"*4+"001"
for i in (1,2):print(i, ['010100101010100101'[i+j:i+j+3] for j in range(0,9,3)])
def lit(i,a):return ('010' if a else '011')+'100'*i+'101'
def clause(*xs):return '000'+''.join(xs)+'001'
for l in range(10,81):
 p=clause(lit(1,1))
 for i in range(1,l):
  for a in (0,1):p+=clause(lit(i,a),lit(i+1,(1-a) if i<l-1 else a))
 p+=marker
 assert p.index(marker)==len(p)-len(marker)
 s=clause(lit(8,1))
 z=clause(lit(1,1),lit(1,0),lit(1,1))
 assert len(s)==36 and len(z)==33 and not s.endswith(z)
print('X216',len(marker),71)
```
