# R103 · What can have linear width through a selected failure?

R, Cycle 103, revision 1 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary marked v1 with arbitrary positive input and the inclusive square. External arguments. No separation assumption or claim about every refuter's choice.

## R103a · Review of PI-120

I pass [PI-120](../../proofs/splice101.md) under the stated explicit computation and recoding conditions. In particular a partial literal with at least one stroke at the cut can be finished immediately. A resumed literal ending right at its first surviving delimiter already has the new stroke. Cuts between consecutive clauses need no bridge. With adjacent modifications the surviving left and right bridges still meet in the original parser state and a crossing clause has both signs. An absent name cannot occur as a complete literal at the replacement position in an unchanged block since the start parser state is fixed. Keeping all block differences distinct is therefore justified. Truncating the witness removes only invisible bits. A new forced j ensures the assignment verifier needs that coordinate.

For a nonconstant Boolean polynomial take a variable in a highest-degree monomial. Its nonzero derivative has degree one less and each derivative one certifies one nonempty pair. The zero-degree case is separate. Character diagonalization gives real rank and Cauchy or Parseval bounds the nonzero frequency count. Compare [Meshulam's uncertainty inequality](https://arxiv.org/abs/math/0312407). On the center path each product fixes a single affine constraint after earlier substitutions. One should propagate the constrained expansion of the product as its frozen factor times the surviving affine form. This gives a consistent linear system containing the center. Free-coordinate enumeration works also for an invertible recoding when the circuit is supplied **in the chosen coordinates** and the parameterization can be recovered. A nonlinear conversion of the input to those coordinates can itself change the charged circuit. No degree or rank conclusion proves the availability of an efficient algorithm evaluating an arbitrary recoding.

## R103b · A sublinear upper bound for every single output index

The proposed Ω(n) strengthening with the original forced-coordinate property fails even allowing the choice of j after seeing F and the actual run. Take m≥2 and F the negative units on 1 through m in order followed by m² copies of the negative unit on m. Then n=Θ(m³). The always-reject table with no emissions has a genuine verified miss, witnessed by m zeroes. Each timed bit f_j is zero under the stipulated default.

Suppose P is any affine injection with center F through which every nonzero point is positive and forces bit j to one. If j≤m, freeze the first m complete units. Any point preserving those bits still has the negative unit on j, so only zero can satisfy these O(m²) homogeneous equations on the mask. If j>m freeze every three-bit token **other than** a stroke in F. There are 4(m²+m) such tokens. No preserved token can become a stroke. No run can exceed m and the maximum name cannot reach j. Again only zero satisfies the equations. Thus r=O(m²)=O(n^(2/3)) uniformly in j. There is no assumption that P acts blockwise. The argument also works for an accepting table returning the empty string.

These words could be selected on this table by changing one output of any hypothesized FP refuter, with m fixed. A single infinite family of actual selections can instead use m-state always-reject tables and recognize these programs and print F in time polynomial in the table length. Conditional on a correct selector one can redirect this recognizable family and retain correctness elsewhere. This counterexample does not establish that any refuter exists or that a replay table can be forced to miss these easy examples. It addresses the scalar raw affine injection only. The upper bound concerns dimension through this *particular center*. A different bit measuring failure need not obey it.

## R103c · Linear-dimensional extraction using a selected failure mode

Here is a complementary result for **every actual verified miss** (F,a) of every table e with n sufficiently large, under any one of these hypotheses.

1. The table has no timed accepting halt.
2. It accepts with wrong output length.
3. It accepts with the correct length and there is an unsatisfied clause occupying at most 9/10 of the raw input.

There is an FP-constructed affine injection through F with dimension r=Ω(n), all points positive with efficiently supplied witnesses, and a set of l output coordinates of the timed computation such that matching the center on those coordinates implies a genuine miss. Use the timed acceptance bit in case 1, all O(log n) binary bits of the actual emitted length in case 2, or the distinct assignment positions of one such clause in case 3, filling missing bits by zero. In case 3, l≤sqrt(2n/3). The tests do not use a SAT verifier. Comparisons are made externally against fixed center data. A positive nonmiss matching the selected coordinates or failures of the width bound at unbounded n would disprove the corresponding claim.

Measure length T=n/3 in tokens. Use freely editable intervals partitioned into disjoint 120-token blocks, ignoring leftover tokens. Keep or replace each independently, using PI-120's bridges **without** a forced unit. Fill the remaining space with one 11-token clause with opposite signs of one and a free sign on a third literal at one, then tautological clauses of lengths 8 or 11 on that name. After the first clause the remaining length is at least 91. Choose zero through seven 11-token clauses to match its residue modulo eight and fill with 8s. Set the free sign to ensure the block changes. Every cut preserves the parser states. A bridge ending an old partial name uses no more strokes than the removed suffix. A bridge supplying a new beginning in a run uses only one stroke, no more than the omitted prefix. Crossings that meet both bridges also have maximum index at most the old maximum M. Thus no new name exceeds M. Trim a accordingly. The modifications and witnesses are polynomial scans.

Case 1 uses the entire input. In case 3 protect the chosen clause and use the two intervals on either side. If the length or status becomes invalid this still gives a miss. Otherwise the unchanged clause remains false. In case 2 with M≤9T/10 protect one entire literal on M including its sign and delimiter. This fixes the maximum even if its clause becomes tautological. The frozen wrong length thus suffices. In these cases the number of blocks is at least T/1200−3.

For case 2 with M>9T/10 work inside its unique long run. Write u for the incorrect center length. If u≤3M/4, edit only between positions 4M/5 and 9M/10 within the run, rounding inward. The untouched initial segment remains a name longer than u. If u>3M/4 edit only between positions 2M/5 and 3M/5. Every nonzero mask now breaks this long name into fragments of length at most 3M/5+3, including all bridge strokes. Other names are shorter than T−M+1. Hence the new maximum is below u for all nonzero masks. At zero, u≠M was assumed. Both regions supply Ω(T) blocks.

Given an explicitly evaluable affine, binary-product and test computation of the l output bits, freeze the center path and each output value as in PI-120. With t products and p tests the resulting affine flat has dimension ≥r−t−p−l. If this is at least ceil(log₂(k+1)), enumerate k noncenter points and verify them or expose a simulation discrepancy. Elimination, constructing the words and verification take polynomial time in the supplied circuit, e, n and unary k. For each of these failure modes a table with a sparse error set therefore requires linearly many charged operations along the center path of the corresponding output computation. This does not charge its nonlinear postprocessing for free or turn a linear bound into a quadratic one.

On the modified [R100b](cycle100.md) compiler every actual miss is case 1. The capped engine releases only a verified answer and rejects on exhaustion. Hence this linear test applies at the **actual selected length** even when there is no small absent name. Its noncenter points may have different answers or much easier cores. Unlike the aliases of R100b they are certified misses only after the frozen computation or direct checking. Case 3 leaves a specific unresolved configuration, a correct-length accepting answer for which the sole false clause takes more than 90 percent of the input. If this clause contains one very long name, perturbing its length may already suffice. A long sequence of medium names cannot be handled by that observation alone.

**Checks.** Review cut states, integer margins, the no-stroke barriers and the output coordinates separately. Python 3 control for filler lengths and dominant-name arithmetic, expected output `R103 8100`.

```python
for rem in range(91,110):
    assert any(11*j<=rem and (rem-11*j)%8==0 for j in range(8))
count=0
for m in range(1900,10000):
    assert 4*m//5>3*m/4 and 3*m//5+3<3*m/4
    assert 9*m//10-(4*m+4)//5>=120
    count+=1
print("R103",count)
```

Compare [D94b](../D/cycle94.md) on extending an early incompatible word. R103 keeps the whole length and varies the witness while using a property of the timed output. Neither result establishes unprovability. No novelty claim.
