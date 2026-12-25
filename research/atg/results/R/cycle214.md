# R214 · Repair by restricting the terminal clauses to the shared output

Cycle 214, R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md). Use all 36 transitions per state, hidden work origins, unrestricted positive inputs and any satisfying output through the inclusive square. Paper arguments only. No separation premise or novelty claim.

## R214a · Independent audit of [E213a,b](../E/cycle213.md)

Pass with the stated local certificates. An unhandled witnessed loss, a charged update omitted below, or a later list whose length exceeds the fixed polynomial would invalidate this audit.

* A patched short entry succeeds unless the initial compatibility test already gave a batch. No right scan is possible in the first n+1 updates. On unlisted inputs the outer patch of [D94a](../D/cycle94.md) preserves every success of the inner table, including a final emitting update. Thus a witnessed loss is an inner loss. If there was no first-wall admission through Q, e itself failed. The listed long entries all had live admissions through Q. Hence this word is new.
* At an admission the actual depths or their W representatives survive the write checks. Every site read by the endpoint reconstruction has a justified initial trit or virtual write. The common edit moves through legal positions in each feasible case and restores the actual endpoint. For zero travel one must use the pending row immediately and the physical input representative must be correct. With coincident walls and equal-length suffixes one can use corresponding physical positions throughout the substituted suffix and store its virtual symbols by offset. A zero-cost reset from the wall to the first suffix cell would not be valid.
* For the supplied F=P S, truncation gives a P Z witness regardless of what was printed. Failure of e there gives a fresh missed word by the ending test. Success supplies an actual replacement answer. Correcting it by [PI-166](../../proofs/join206.md) gives a model of F. The initial b₀+d emissions either disagree with it (or overflow), producing the k extensions of D94b with distinct tags, or they replace the corresponding b₀+d positions. In the latter case exactly max(0,v′−b₀−d) remaining virtual bits and max(0,v−max(v′,b₀+d)) padding bits complete v. Delay acceptance only through the final pad. The E+t−r charge is relative to the successful substituted run, already including the pre-cut computation. A foreign admission after the substituted deadline cannot conceal a successful run if that shared prefix and virtual endpoint are live. No preservation outside the list is used.
* With U as in E213b the recurrence is invariant because u+bitlength(N+2)≤2U≤U². The maximum includes earlier singleton lengths. An extension batch has its own final linear enlargement. At most k fresh returns are used. Checking actual prefixes, rebuilding from e and simulating all traces stay polynomial for fixed proposer and selector. No step assumes an internal choice of a shortest miss.

## R214b · Pre-cut substitution without an autarky

**Proposed conditional theorem.** In E213a,b one can replace the autarky, mask and unary generator requirements for any subset of the long offers by the following rule. Retain the cut, timing, history and edit checks, including a live first right scan through Q for each listed long word. For one such offer let F=P S, with |S|≤W. Set c=min(W,b₀), where b₀ is the number of emissions strictly before scanning the first bit of S. Let p be the first c emitted bits. Require c≤v, the old maximum. If this fails on a listed input one already has k extension errors. Use

    H = P (S restricted by p) Z

where the restriction deletes clauses already made true and removes literals fixed false from the rest. Use a tautology Z on name one fresh as an ending against B. Require |H|≤|F| and apply the [A202b](../A/cycle202.md) test to this actual replacement. In particular, if the restriction saves ≥h+3 bits for h=24+9 ceil(log₂ k), one of k tags fits with ≥3 bits of shortening. Use the same padding and deadline test as E213a with v′ the maximum of H. Negation requires a legal such offer for which the pullback, size or horizon bound fails.

**Control.** Offline compute p on each listed word. Keep a trie on these ≤k strings of length ≤W. Follow it on literal emissions only, stopping after W bits. A mismatch disables future substitution starts, leaving prior starts intact. At the registered cut save this ID or include it in the chronological letter as in [X201b](../X/cycle201.md). Require an exact match of p and c for the chosen offer. A trie node identifies the exact string, including the empty string. Use a capped maximum at W+1 for P saved at the cut and compute v and v′ from the exact terminal strings. Every name in S has index ≤W and the nonempty positive P has a variable, so v′≤v with equality for v>W. The extra trie has ≤1+kW nodes. Saving IDs, even with all registered histories of [X206a](../X/cycle206.md), costs only a constant product of polynomial bounds. Autarky checks for other offers use their own bank. Truncation, restoration, timing, halts and refusals are unchanged.

**Extraction.** On any actual admitted loss, first compare the supplied satisfying assignment with the pre-wall emissions. A conflict or excess gives k genuine e misses by the extension argument, including on foreign inputs. Otherwise the witness extends p and its truncation satisfies H. This also shows that no empty residual clause occurs on this branch. If e fails on H return that fresh error. Otherwise its model extends p, since e saw the same input through the first arrival to the cut, and it emitted those c bits before any change could be observed. Extend that model to v by zeros. Every deleted clause was satisfied by p and every remaining one is satisfied by its residual. Thus the extension verifies F. Any divergence of this new model from already printed bits again gives the extension batch. Otherwise the E213a suppression and padding calculation gives a success, contradicting the supplied loss. For related clause simplification compare [Notes on Satisfiability-Based Problem Solving, unit propagation](https://www.cs.sfu.ca/~mitchell/satisfiability-based-solving/05-Linear_Time_SAT.pdf#page=1). No claim of general SAT simplification is needed.

**Strictness at a fixed cut.** Fix k=2, h=33, S the 36-bit positive unit on name 8. For arbitrarily large l>9 let P impose x₁=1 and a chain x₁=…=x_(l−1)≠x_l by the usual two clauses per edge. End P with one clause of four repeated positive literals on name 1 as marker. It is the first occurrence. Indeed any unaligned occurrence of four repeated 010 100 101 triples would force either adjacent sign tokens or a close followed directly by a sign, both illegal. The earlier clauses have width at most two. Use a fixed e that scans right once, emits eight ones at the start, keeps both work heads still, and rejects at the wall. On B consisting of this one witnessed miss, p deletes S, a fresh 33-bit tautology fits and ordinary rewind works with W=36. The prebudgeted constant cutoff is exceeded eventually.

Every autarky satisfying S must set x₈. Setting either endpoint of any edge forces setting the other, because one of the two edge clauses has a false literal at the fixed endpoint. Hence the entire assignment 1^(l−1)0 must be set. A unary machine producing those labels needs at least l states on indices 1 through l, since a repeated state would repeat the last zero at an earlier index. This exceeds every fixed polynomial in the bitlength of the Θ(l²)-bit input for the fixed e,k. The example separates certificates at this cut, not the existence of other interventions. The easy rejecting program supplies no obstruction to Many.

**Remaining task.** Very little may be printed before a cut, and no timely detectable cut or common edit is forced on actual selected words. No implication from a batch to an independence result follows. The theorem is external, including the FP conclusion for a polynomial proposer. No PV₁ verification of the compiler is claimed. Test the disagreement extraction before assuming the substituted question is positive, and test whether printed information comes strictly before the cut.

**Control.** Python 3, expected R214 6912. This checks only clause restriction.

```python
from itertools import product
def ok(c,a):
 return any(abs(x)<=len(a) and a[abs(x)-1]==int(x>0) for x in c)
tests=0
for r in range(4):
 for p in product((0,1),repeat=r):
  for c in product((1,-1,2,-2,3,-3),repeat=3):
   kept=tuple(x for x in c if abs(x)>r)
   for tail in product((0,1),repeat=3-r):
    assert ok(c,p+tail)==(ok(c,p) or ok(kept,p+tail))
    tests+=1
print('R214',tests)
assert tests==6912
```
