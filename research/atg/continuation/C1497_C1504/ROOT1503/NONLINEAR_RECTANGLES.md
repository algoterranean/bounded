# ROOT1503.2 — First signed ATA calibration with genuinely nonlinear moving block spaces

G1497 correctly notes that the previous source block bounds in fixed projection subspaces, together with fixed divisibility, reduce to ordinary linear lattice separation. Here is a restricted but genuinely **nonlinear** source-family criterion where the complete linear lattices of allowed first-failure block sums cannot separate the small anchor at all, while rank bounds and simultaneous type-discard do. This is not arbitrary ordinary proof noncollapse: the special source condition also has a simple rectangle/matching proof and the two-site case has a determinant alternative. It advances the specific geometric mechanism beyond fixed-space linear duals. No claim that all actual proof diagrams have this structure.

## Actual source structure

First stage has two independent finite witness-index choices: i∈{0,...,6} (an odd path of 7 vertices), j∈{0,1,2} (three columns). They can be encoded with five independent complete-pair YES witness bits on the same tautological source, with two subsequent known range checks rejecting row7 and column3; or as two genuine standard index CNFs with one-hot witnesses. Fix actual physically constant-YES native code Hyes, d=2, real first terminal t=1, use original legal Ftaut/Fno and complete distinct challenge tags as in ROOT1487/E1486. The first-stage admitted choices are exactly the 7×3 index grid with genuine traces and separate valid witnesses. The following two raw formula terms choose Fno on a specified rectangle and Ftaut outside, with canonical real YES reply only valid on Ftaut. These expressions are finite FP tests on the earlier separate witness bits; for fixed finite grid they are expressible by finite nested ifHead tests (decision tree), so no oracle or unvalidated hidden SAT truth. More generally rectangle selection predicates can depend on public earlier complete data, but must choose rectangles with the following source-guaranteed structure, not depend on the selected (i,j).

Color the six edges (0,1),(1,2),...,(5,6) alternately color1/color2. First failure set B1=S1×T1: S1 a union of any chosen color1 edges (each color's edges form a matching), T1 any column subset. Second failure set B2=S2×T2: S2 a union of chosen color2 edges, T2 any column subset, with rectangles disjoint as an explicit source condition. A harmless wrapper chooses B2 empty if selected rectangles overlap; does not select a valid candidate. Then the two actual remaining Q checks fail exactly on their respective rectangles. This permits arbitrary public flags, not fixed predetermined success. Actual all-failure would imply these two rectangles cover all 21 first-stage admitted tuples. A simple independent reason this cannot happen: S1,S2 proper subsets of an odd path, and if the row sets overlap, disjoint rectangles force disjoint column sets; if they don't overlap, their union has even cardinality and cannot cover 7. We intentionally verify the arithmetic method on this structural source class, not conceal the easier combinatorial proof.

## Nonlinear signed normalization independent of the source flags

Use two-site Mat2(Z), standard e1,e2; p1=2,p2=3, t=2,m=10. For color1 edges prescribe vectors α_e=e1,e2,e1+e2 in their path order, and for color2 β_e=e1,e2,e1+e2. Choose integer vector labels A_i,B_i by the two path recurrences:

    A_i+A_{i+1}=2^m α_e on color1; 0 on color2;
    B_i+B_{i+1}=0 on color1; 3^m β_e on color2.

Start provisional A0=B0=0 and recurse. Adding the alternating kernel (−1)^i times one common vector preserves every adjacent sum. Because there are seven vertices its coordinate sum is exactly 1; hence adjust independently so Σ_i A_i=2^t e1 and Σ_i B_i=3^t e2. This uses only the known edge incidences, NOT the selected rectangles, their Q outcomes, or a successful candidate.

Assign column vectors

    v_0=e1, v_1=e2, v_2=−e2  (sum e1);
    v'_0=e1, v'_1=e2, v'_2=−e1 (sum e2).

For actual first-stage (i,j) give signed integer tensor

    W_ij=A_i v_jᵀ+B_i (v'_j)ᵀ.

Thus the independently evaluated anchor is X=Σ_ij W_ij=diag(4,9), rank2, ||X||1=13. This map is fixed before flags are known; it is not a weight invented on a selected successful row. W_ij may have signed or zero entries.

For arbitrary selected B1,B2, actual first-failure aggregate tensors are

    T1=2^m(Σ_{e chosen color1} α_e)(Σ_{j∈T1cols}v_j)ᵀ,
    T2=3^m(Σ_{e chosen color2} β_e)(Σ_{j∈T2cols}v'_j)ᵀ.

The terms not designated to that color vanish by complete-edge cancellation. Each is rank≤1, with both left and right directions varying with the actual selected edge and column flags. Content is ≥2^m or3^m respectively. **The additive lattice spanned by ALL possible nonzero T1's is exactly 2^m Mat₂(Z)**: choose one of the first two color1 edges and one of the first two columns, obtaining each 2^m E_ab, and choose other rectangle empty. Likewise all T2's span 3^m Mat₂(Z). Thus their combined linear lattice is ALL Mat₂(Z), since gcd(2^m,3^m)=1. There is NO linear lattice functional separating X from that combined lattice; a fixed bounded-rank linear space cannot contain all possible Tj directions. This is the precise nonlinear gap relative to G1497's sublattice reduction. Correlated restrictions between simultaneously allowed rectangles could of course give other linear certificates on the source incidence (and elementary matching proof); we claim failure of only this per-block additive lattice separation.

## Simultaneous genuine ATA argument

If no joint success, X=T1+T2. Expand X^⊗N by first-block type k. Each ordered product has rank≤1, so type block rank≤binom(N,k). At 2 discard k≥ceil(N/5), preserving congruence mod 2^{m ceil(N/5)}; at 3 discard N−k≥ceil(N/5), preserving mod 3^{m ceil(N/5)}. Each retained approximant has rank≤Σ_{k<ceil(N/5)}binom(N,k), hence geometric rate≤h(1/5)<log2=F(X). Simultaneous normalized precision β(log2+log3)=2log6≈3.5835>log13≈2.5649, while each separately <log13. A1 forbids all failure. Unlike fixed projection sectors, these are genuinely nonlinear rank-one block bounds from unknown actual choices; they do not hold on the entire additive source lattice. A simple determinant contradiction (two rank1 blocks with high independent divisibility) is another proof in this two-site setting; no claim A1 is indispensable or establishes an unknown open problem. The advance is a non-posthoc source family where **nonlinear geometric bounds genuinely add information beyond linear block-lattice membership**, so the abstract signed technique need not collapse to the fixed projection/Smith-only argument.

Next target: extend rectangular failure support or varying low-geometry block construction to actual ordinary proof first-failure context without assuming rectangles per literal, potentially multileg conditional fibre geometry (where simple determinants no longer suffice). General FP term can select arbitrary nonrectangular key sets, so this is not independence. Root ROOT1503 primitive-anchor tensor-slice barrier remains fully compatible: this argument discards selected complete types, does not solve the entire tensorized normalized moment equation.

Verification: nonlinear_rectangles.py verifies weight normalization, all allowed rectangle pairs, base rank/prime content and actual disjoint coverage behavior, spanning rank-one matrix units and exact strict A1 inequalities. Actual native source is mathematically expressed by the established E1470 conditional witness grammar and packed t=1 records; no new full native evaluation of all 21 tuples claimed. No push.

Additional actual native fixture `RectNative.lean` uses five independent genuine initial tautology calls, exact complete-pair tags, nested original ifHead decision expressions for row<7, col<3 and public disjoint rectangles, and actual full original packed records. Four evaluated controls `(row,col,stage1 passes,full passes)` are (0,0,true,false), (1,2,true,false), (6,1,true,true), (7,0,false,false). Thus both actual residual kinds, a genuine successful candidate and the pre-stage range exclusion are exercised; not all possible public flags evaluated natively (structural mathematical proof and 2505 discrete disjoint flag cases handle those).
