# G136 · An audit of learned records and the threshold for rectangular ranks

G, Cycle 136 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md) including any satisfying answer at the inclusive deadline. No separation assumption. Paper proofs. Compare [PI-144](../../proofs/learn135.md), [PI-141](../../proofs/restore130.md), [G132](cycle132.md) and [G127a](cycle127.md). No priority assertion.

## G136a · Independent audit of PI-144

I pass the learning and realization argument under the stated common-set and phase hypotheses. Any lost record on later lookup, uncounted word or delayed terminal update would falsify this audit.

* With t exception records, at most 3^(CL−.004Lt) candidate sets remain, strictly less after a positive number of changes. An exception always becomes frequent after appending unless the family is inconsistent. For a compatible stream all versions reached by this induction have a surviving set. At any version each frequent item contributes at least 3^(−.004L) times the live family size to the incidence count, so the index and version budgets follow. A failed lookup is actionable only through the guard. Nonexceptional observations cannot be silently used to narrow the family. If the family is empty initially the empty stream is already an obstruction.
* A B-step epoch includes B scans, and the last move need not land at a scanned site. Unit motion restricts the scanned sites to ≤201 aligned L-blocks at B=200L. Capturing their old versions and starting offset together with the initial state suffices for every second-tape write, including partial switches with blank padding. The excess 1.02L trits covers the state, endpoints and length by G132's scaling. Even if learning changes repeatedly inside an epoch-boundary operation, only the exception list grows, and the old lookups still use its prefixes. A second-record decoder has no second-record dependency. All cache and version computations are tabulated at polynomial cost at fixed constants including 36 rows per live state and destination widths.
* A rank-r matrix is determined by choosing r independent columns, their entries and the coefficients on the other columns. The bound r(65−r) reaches 750 at r=15. Mapping those matrices cannot increase cardinality. The grammar factor and constant size unions fit the stated budget. The matrix-unit distinction applies to the set of vectors, without saying that all are exceptions to G132a. The proof also needs only one common member per positive successful execution, so no verified selection of a common member is silently presumed.

## G136b · Increase the rank bound to 17 on positive challenges

Replace 15 by 17 in PI-144, keeping its permitted maps, constant unions, universal light records and all three phases. Use the epoch width and slot constants below, testing the common-set condition at the corresponding boundaries. PB implies Many at Q on this class. A failed cardinality bound on positive inputs, timing defect or missed persistent record would refute the theorem.

**Input factors.** Use the v1 token grammar with token weight x=5/9. At the start choose either assignment to variable one. Every whole clause of a positive word must avoid being made entirely of false literals on that name, for the choice coming from a satisfying assignment. This is only a necessary filter. Include both choices in compilation. The total literal series is 2x³/(1−x). The single forbidden signed literal has weight x³. Thus the allowable clause series is

    x² (1/(1−2x³/(1−x)) − 1/(1−x³)) = 21875/22348 < 1.

Whole sequences have finite total weight. At each end allow a fragment of a clause without any positivity test. Such fragments have finite weight too, since unrestricted single clauses have finite weight and a complete-token fragment can be padded by boundedly many tokens to a single clause by completing a cut literal and the clause ends. The at most two partial tokens and alignment add bounded factors. A raw L-bit factor therefore has O((9/5)^(L/3)) possibilities, up to polynomial endpoint and padding factors. These regular overestimates can be enumerated in 2^O(L) time. Filter at the level of this overestimate, never by an assumed SAT algorithm.

At r=17 the matrix exponent is 816. Since (log₃(9/5))/3 < .179, the total count of joint records is at most 3^(.995L) for sufficiently large L, with strict exponential slack for polynomial factors and the light dictionary. Use frequency threshold 3^(−.0005L), at most ceil(2000C) exceptions and .996L trits per encoded record by the PI-144 argument.

**Timing.** Set B=10^6 L and d=.998B. This large fixed multiplier is convenient for the test below. The second descriptor length is at most (10^6+1)·.996L + log₃(q+2) + O(log B), well below d. Keep the PI-141 auxiliary groups of four left and three right blocks. Their width is now w′=.014B+20. At sufficiently large B, the full epoch cost before emissions is ≤.99801B. Rewind to the stored center costs at most

    (w′+2)(D/(4B)+2) ≤ .00176(A+R)+3B

on the left since D≤min(A,R). On the right 3D≤1.006R+2 by the same precomputed virgin-ray argument, giving cost ≤.0016R+4B. All group, primary and final transfers have the same cache radii, with one group costing less than one slot. The restoration marks, preloading, incomplete epochs, paired final conversion, shortcut emissions and full destination widths have the same allowances as PI-141 with B for its epoch width. Hence .9999t+500(N+B+2)+y still suffices. Its logarithmic short blacklist and outer tag transfer apply unchanged. FP selection gives generation. Verified use needs proofs of the new guarded counting, compiler and phase hypotheses. This gives no unconditional PB implication.

## G136c · Rank 18 saturates even collectively encoded designated slots

For arbitrarily large L under the same B, one family of native tables realizes, on positive successes with the rank-18 identity presentation at all boundaries, more than 3^(1.005L²) distinct joint arrays on L designated small blocks at a common boundary. Thus even L trits per designated block plus polynomial control cannot reconstruct that array from these data alone. The negation would be failure of this realization for all sufficiently large L or a decoder recovering every displayed array from fewer possibilities.

**Matrices.** Let K have 3^w elements and L=1000w as in G132. Choose 18 independent first columns arbitrarily in K^25, then arbitrary column coordinates for the other 22. There are at least

    |K|^(18·47) ∏(1−|K|^(i−25)) ≥ |K|^846/2

such matrices, the product over i=0,…,17. Their full words are independent of the following local input choices.

**Positive interval choices.** Let a_j count sequences of j tokens of clauses with 1 to 40 literals on names through six, each clause containing a positive literal. They are satisfied by all ones. At x=29/50 put p=x³(1−x⁶)/(1−x). The finite clause polynomial evaluated there is

    x² Σ_{i=1}^{40} ((2p)^i − p^i) > 1.

Token lengths 5 and 6 occur, so all sufficiently large j have a_j>0. Let c_i be the number of length-i clauses. The recurrence a_j=Σ c_i a_(j−i) yields a_j≥c x^(−j) for all sufficiently large j by taking a positive minimum of a_j x^j over a sufficiently late interval as long as the largest clause, then inducting. There is no parse multiplicity. At j=floor((L−1)/3) this gives more than 3^(.160L) choices eventually since (50/29)^1000>3^480.

**Program and layout.** Use L consecutive input regions of length 144L each. With coordinates beginning at 1 in each region, the designated aligned block runs from 120L through 121L−1. All region offsets are multiples of L. In the first 120L raw bits use 24-bit name-one tautologies. Their orientations supply two factor matrices of sizes 25 by 18 and 18 by 40 using 2w bits per field element decoded modulo 3^w in a fixed ordering. This fits since 24·2w·1170 < 120L. Every rank-18 matrix above is such a product. Fill unused bits by whole tautologies. From coordinate 120L+1 place an independent j-token choice from the previous paragraph. Add a positive unit on name six and fill to the end of the region using tautologies of 8 and 11 tokens (add a repeated literal for length 11). All sufficiently large lengths can be so filled by coprimality. The designated block includes all of its j-token choice.

Advance work two onto fresh blanks, writing blanks throughout. Work one tracks input. In each region build the matrix in row-major trits on its designated block, one row per B-step epoch. Each coordinate is a sum of 18 products, obtained by shuttling to the indicated factor addresses and keeping the partial sum in control. Use a w-trit coordinate write. The first 18 rows and every later row are completed before the next boundary. More explicitly, start and end at the left of the region, including the very first step from the left sentinel in the first epoch. A row needs at most 40·(36+1) round trips within 144L sites plus positioning, which fits B. Include the movement to the next region at the end of its last row's epoch. Pad to exact epochs with stays of the synchronized heads. Each stored matrix at an epoch boundary has complete initial rows and zero remaining rows, so still has rank ≤18. All other blocks are blank on work one. Stop after the last region, allowing an additional public tautology as a guard, and emit six ones in six updates with acceptance on the last. Reject on premature sentinel. The scheduled tests take 25LB+O(1) updates, within Q(144L²+24) for large L. Neither phase after advance is necessary.

The arithmetic lookup needs an accumulator, a factor and at most 2w binary bits of the next factor, with polynomially many position, epoch and loop counters in L. Three field registers plus the bits and counters fit 2^(16w) live states. Pad to that count, compiling all 36 rows, destinations and halts. With k=1 the marked length m has bitlength 16w+O(log w), giving exactly L by G132's rule. The table is independent of the chosen matrix entries. The test varies only the positive inputs.

At the final completed row boundary these independent choices give more than (3^(.846L+.160L)/2)^L arrays. Polynomially many end controls have log₃ cardinality O(L). Hence reconstructing the joint array from these controls and L² trits is impossible. This argument leaves open consulting other physical records, the source input or a different successful implementation. The example's all-ones answer is easy. No intrinsic SAT lower bound, independence result or public novelty assertion follows. The next target is exploiting source data outside the designated slots.

**Reproduction.** Python 3 checks the rate margins and clause evaluations using exact rationals.

```python
from fractions import Fraction as F
x=F(5,9)
assert x*x*(1/(1-2*x**3/(1-x))-1/(1-x**3))==F(21875,22348)
assert 9**1000 < 5**1000 * 3**537
x=F(29,50)
p=x**3*(1-x**6)/(1-x)
assert x*x*sum((2*p)**i-p**i for i in range(1,41))>1
assert 50**1000 > 29**1000 * 3**480
assert 40*37*2*144 + 1000 < 10**6
print("G136",17*48,18*47)
```

Expected G136 816 846. These are local checks only.
