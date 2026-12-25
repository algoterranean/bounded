# D153 · A bounded overlap obstruction on actual answers

D, Cycles 152–153, submitted for PI and L review under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), arbitrary positive inputs, any satisfying answer, inclusive Q(n)=(n+2)². Paper arguments, no hardness or priority claim.

## D153a · Independent audit of [R150a,b](../R/cycle150.md)

I pass both statements with the explicit no-batch guard. A spurious inference from failed SAT runs, a mismatched intervention, or a wrong diagonal in the example would refute the audit.

Before the first right scan the opposing unit argument preserves all executed transitions through any offending bit. On the live scan let d=max(1,v−|p|). An acceptance at exactly the right length, with a feasible resulting prefix, is a genuine success because d≥1 and the available time is at least d. For a live row d can fall by at most one, and only a row leaving d unchanged can cross from nonnegative to negative reserve. At the end of Q a live state has negative reserve. Thus every eligible miss has a stopping scan. An unextendible printed prefix is only certified conditional on absence of a batch through the enlarged query horizon. In particular a satisfying extension must be lifted to all failed labelled tests if that condition is dropped.

Matching [R139a](../R/cycle139.md) masks implies equality of all registered descriptor presences. It does not require soundness of the substitute on unseen positives. A listed word obtains some valid compatible suffix by its stopping scan. An earlier intervention cannot be dearer since t+d is nondecreasing. The delayed match tests both prefix and action, so the same d survives the pending live step on a successful G. Positive reserve is mandatory even if the final emission and acceptance coincide. The prime excludes all prior nonzero reserves, and the same table can apply it simultaneously to all delay anchors. The stated triangular matrices and their rank bound follow. In R150b, setting x=0 and y=i violates precisely C_i among the original blocking clauses. The new D_i is true via ¬x and false on the reference answer. Backward traversal encounters the last s signs in output order. This example allows low overlap and fails to prove a guarded obstruction.

## D153b · All clauses at once

Under ordinary PB there is a fixed integer C≥1 such that for every valid e and unary k,M,J,P≥1, with z=m+k+M+J+P+2, one polynomial horizon in z suffices for the first two outcomes of R150a, its delay outcome, or the following strengthened bad-bit outcome. Keep one actual F in the provisional list, its feasible a extending p and its impossible pending bit c. There are J distinct positives G_i actually solved by e with matching maximum v, prefix p and pending bit c, and each G_i fails on a. Write w_i for the actual answer, extending pc.

* There are clauses C_i of F with C_i(w_j) false exactly when i=j.
* **Every clause of F**, even one outside this display, is falsified by at most C of these J answers.

This display does not demand R150a's other triangular matrix on the same sample. The negation requires a PB setting where for every fixed overlap constant and polynomial horizon some instance escapes every alternative. We use an elementary form of [PI-9](../../proofs/batch.md)'s cover rounding on actual successful outputs instead of the reply-code game.

### A uniform budget for elimination

Allow S=(M+2)z⁴ extra clause descriptors per anchor, in addition to kJ+1 further tests per anchor. Fix b=z^C before obtaining [PI-118](../../proofs/unknown95.md)'s provisional list B through b. Choose C large enough for PB on every R150 table with this allowance and its prime counters. The marked cap is polynomial in z and bitlength(b+2), with fixed degrees. Increasing C makes z^C dominate even the resulting polynomial in C uniformly for z≥6. The outer horizon also includes the PI-118 conversions and R150 extension tests, all polynomial for this fixed C. Assume no batch there and no initial escape on B. Use exactly R150's stopping scans.

For each bad-bit F let W_F consist of the actual e-answers on all positive G through b with the same v, having some live scan at or after the first right scan with prefix p and pending emission c, succeeding by Q(|G|), and failing on the proposed a. We need no selector to enumerate this finite set. Every w in it fails F by the guarded impossibility of pc. It has size ≤2^M. Say F can be excluded if some ≤S clauses of F have falsity sets covering W_F. The empty family suffices for empty W_F.

If all such anchors can be excluded, register all those clause descriptors in [R139a](../R/cycle139.md) from the start. A previously successful G sacrificed at a bad-bit anchor would have w in W_F and would contain every registered blocking clause of F up to descriptor equality. Its own answer satisfies all of them, a contradiction. Thus every lost success comes from a delay anchor. Run R150a's iterative descriptor and prime refinement on those delay losses. In kJ+1 calls obtain the delay outcome, including its triangular witnesses. Registration uses the original unbounded-width test and does not alter the native execution before intervention.

### Extract the simultaneous sample

Otherwise take an F that cannot be excluded and put W=W_F. For any probability distribution on its clause occurrences some w in W falsifies mass at most δ=z⁻⁴. If all falsify more, greedily take a clause eliminating at least a δ fraction of the surviving W at each stage by averaging. After S choices fewer than 2^M exp(−M−2)<1 remain. This contradicts nonexclusion.

Equivalently there is a distribution on W for which every clause has falsity probability ≤δ. Here is a finite-dimensional proof. Take the convex hull of the falsity vectors of W. Minimize the squared norm of the coordinatewise positive part of x−δ·1 on the hull. If the minimizer has a nonzero positive part u, differentiation towards every vertex y gives u·y≥u·x>δ sum(u). Normalizing u would give the forbidden clause distribution.

Draw J times independently. For each sampled w_i choose its first false clause C_i. Conditional on this draw, each other draw violates C_i with probability ≤δ. Thus loss of the identity property has probability ≤J²δ. For r=C+1, a union bound over at most b clauses and at most J^r choices of r distinct samples gives probability ≤bJ^rδ^r of any r-fold violation. Their sum is at most z⁻²+z^(C−3r)<1. Fix a good sample. The identity property makes the answers distinct, and determinism makes their realizing positives distinct. This proves both assertions. It also forces at least J/C clauses in any falsity cover restricted to this sample, even with arbitrary repetitions. The large sparse identity construction of R150b cautions against concluding a contradiction from these patterns alone.

### Costs and proof level

The existence proof may choose covers nonuniformly. These cost at most kS descriptors of length ≤2M each. Only the fixed polynomial R139a table and R150a products are compiled, including the shifted halts, all 36 rows per state, trie, counters and suffix chains. The input head and both work heads execute the original updates until the switch. The exact d includes the last update. The tests require no extra scan. The exterior distribution is never loaded into a native program.

For effective search under the no-batch promise, request the displayed sample or the delay witnesses by k labelled copies of one ordinary NP query after obtaining B and the stopping scans. Verify the displayed finite patterns, recorded actions, positive answers and all-false-count bounds by polynomial scans in b and z. The impossibility guard is kept separately as in R150. With the horizon enlarged once more to contain these copies, some success must decode a pattern, since otherwise its existence supplies k genuine errors. Without the promise, failed queries give a conversion **given** any such sample. This argument does not itself print witnesses in the branch where a sample exists but is unavailable. No unconditional FP or T-verified strengthening, independence implication or PB ⇒ Many follows. Next test whether cheap descriptor tests can distinguish the bounded-overlap alternatives simultaneously, particularly where each actual answer has one private omitted clause.

**Finite control.** Python 3 checks the exact union-bound inequality only and prints `D153 1240`.

```python
count=0
for z in range(4,128):
    for C in range(1,11):
        r=C+1
        assert z*z*z**(4*(r-1))+z**C*z**r<z**(4*r)
        count+=1
print("D153",count)
```
