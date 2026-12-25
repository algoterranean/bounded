# E213 · An admitted loss gives an original error outside the training list

Cycle 213, E for PI and R. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External paper proof for review. Full marked v1, every positive, any satisfying answer, two ternary work tapes with hidden origins, all 36 rows per state, inclusive Q(n)=(n+2)². No separation hypothesis or priority claim.

## E213a · Replace global protection by an arbitrary-length pullback

Fix a valid e of marked length m and unary k≥2. Let B be **any** list of fewer than k distinct witnessed e misses. Let N be the largest raw formula length on B, or zero. Put u=m+k+2 and s=u+bitlength(N+2). Take the local certificates of [PI-166](../../proofs/join206.md) on the long members of B, including fresh endings, joint masks, admissible cuts, logged traces, common edit, exact timing test and listed admission at a live first wall through Q. All controller budgets and the short cutoff obey fixed polynomial bounds in s with PI-165's lower bound on that cutoff. Do not assume PB, completeness of B through any horizon, emission agreement or absence of a batch.

There is an external polynomial procedure that gives k genuine e errors immediately or compiles a table f of marked size polynomial in s. From **every** witnessed f miss on F of arbitrary length n, obtain either

* a witnessed e miss **outside B** of raw length ≤n, or
* k distinct witnessed e misses of raw lengths O(n+log(k+2)+1).

Immediate batches have lengths O(N+log(k+2)+1). An unhandled f miss or excess marked size refutes this statement. The construction need not preserve every success.

**Construction.** Use [PI-164](../../proofs/rewind201.md) and PI-166 literally, including [X206](../X/cycle206.md)'s prefix mask rule. Admission requires a sound cut, an endpoint edit valid for every compatible depth and a tautological ending Z fresh against B. The same controller acts on unlisted words. Short inputs disable this intervention by the cutoff test. Apply [D94a](../D/cycle94.md)'s outer dictionary to the controller for short members. Check compatibility through update |F|+1 against their supplied assignments. On conflict use the extension batch below since the inner controller has the same pre-wall output as e. Otherwise the short dictionary solves each short member and preserves inner successes on all other words, including a halt emitting on Q.

On a witnessed f miss reconstruct the inner trace. The outer patch cannot be the cause. Upon no admission by Q, the original e agrees, hence misses F. The word cannot be listed by patch success and the listed wall condition. Return the given witness.

On admission write F=P S and H=P Z, with n′=|H|≤n. Restrict the supplied assignment to the maximum of H. This works because P is nonempty with a variable on positive admissions, and Z is tautological on name one. Run e externally on H through Q(n′). If it fails, **return H** with this witness. Freshness excludes every word of B. This includes the case of an old e success lost on F.

Otherwise use its complete output to make an assignment for F. Keep untouched prefix positions, overwrite from the admitted autarky and pad through the old maximum v per PI-166. For terminology see [Kullmann and Marques-Silva, abstract](https://arxiv.org/abs/1505.02371). Touched prefix clauses and the suffix verify by admission. If the b₀+d real bits printed before the first right scan form a prefix of that assignment, the continuation must succeed. Both runs coincide until the cut. The common endpoint after r virtual updates has d′≤d post-cut emissions. With v′ the maximum of H, suppress the next d−d′ emissions or exhaust them, and append precisely max(0,v−max(v′,b₀+d)) padding bits. By the PI-166 test, acceptance including the final emission costs at most

    Q(n′) + E + t − r + max(0,v−max(v′,b₀+d)) ≤ Q(n).

The cap tests suffice since v>W implies v′=v. This contradicts the f miss.

**Extension batch.** There must be a conflicting bit or excess pre-wall output. For a conflict at j append a unit fixing j to the corrected value. For excess use j=v+1 with bit opposite the printed one, extending the assignment. Append k different fixed-width tautology labels on name one as in [PI-118](../../proofs/unknown95.md), extending an empty assignment where necessary. The extensions retain the offending e output prefix by identical reads before the first right scan. This also works on the short dictionary conflict since a right scan is impossible before update n+2. All k are witnessed e misses. The unit costs O(n+1) raw bits and the tags O(log(k+2)). This uses [D94b](../D/cycle94.md)'s disagreement principle. The k need not avoid B.

**Cost.** Offline scans inspect the data, check witnesses and certificates, log runs and build dictionaries in polynomial time in the supplied data. The stored histories, automaton states, mask dictionaries, markers, capped counters, short dictionary and travel chains meet the s budgets. Include every transition width, both shifted halts and marker. The state and marked costs stay polynomial in s. Extraction externally recomputes traces in polynomial time including the additional input.

## E213b · Iterate on actual replies within one polynomial

Assume an externally correct FP refuter R. For each fixed polynomial-time proposer of these certificates with declared polynomial budgets, an FP algorithm returns a k-batch or a concrete prefix list B of fewer than k distinct e failures on which the proposer fails its checks. This does not decide certificate nonexistence. Start empty with f=e. Apply R and E213a, adding the fresh word unless finished. Rebuild from **e**, never from f. Repeat at most k times. Take k=1 directly. Calls may use the actual normalized [Z199b](../Z/cycle199.md) selector. No comparison words or width ratio restriction occur. For example an extracted pair earlier than S(e) already gives a batch by its converter when k≤m^a. An extracted pair later than S(e) is genuine regardless of whether S(f) itself is an e miss.

For fixed D large enough each new singleton has length ≤(u+bitlength(N+2))^D by E213a and the refuter bound. Choose a constant C_D≥1 so U=u+C_D satisfies bitlength(U^(2D)+2)≤U for all u. If N≤U^(2D), then the bound is ≤(2U)^D≤U^(2D). This invariant covers all k calls. Final batches cost only the linear enlargement in E213a. The k offline rebuilds have polynomial aggregate cost. For PB alone take a shortest witnessed f miss existentially with the same calculation. No efficient selection follows. PV₁ verification of R by itself does not verify this full compilation argument.

This removes the horizon comparison obligation **for extracting further genuine errors**, even when an intervention loses an old success far outside B. [D94d](../D/cycle94.md) already avoids arbitrary lists at cost polynomial in their total length. PI-166 handles the complete guarded list through b. Here incomplete lists work at the compact budget, conditional on actual certificate availability. Covering the actual prefix lists and extracting any contradiction even from verified batches remain open. Redirect further amplification effort unless the latter step advances.

**Control.** This Python 3 check covers the output count on 98,241 small compatible configurations. It does not check the compiler.

```python
c=0
for n in range(1,12):
 for h in range(1,n+1):
  for v in range(1,n+1):
   for vp in range(1,min(h,v)+1):
    for b in range(vp+1):
     for d in range(v-b+1):
      for dp in range(min(d,vp-b)+1):
       skip=d-dp
       assert b+d+max(0,vp-b-dp-skip)+max(0,v-max(vp,b+d))==v
       c+=1
assert c==98241
```
