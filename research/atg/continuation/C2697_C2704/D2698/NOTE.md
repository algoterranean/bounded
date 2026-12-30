# D2698 — actual U3 ordered-subword source and unitriangular cancellation

## 1. Main new result

This cycle extends the D2690 fixed nonnegative upper-unitriangular
scan theorem and actual U3 native compiler in two ways:
1. A literal formed historical notation recursion computes the
   unbounded ordered-01-pair bias of each significant input prefix,
   not merely the previously verified unbounded prefix-majority
   counter. It is now an actual physical proof-source term.
2. Unitriangular prefix cancellation reduces a variable lower,
   fixed upper interval product to **one** full-range variable
   lower symbolic query and a fixed short prefix removal.
   This exploits the matrix group law, unlike the noninvertible
   finite-state monoids in D2674. The concrete noncommutative U3
   native compiler now fits an actual common G for a two-source
   scan: three actual successive replies, first solving zero,
   second solving one, third solving order bias of their literal
   packed code-word OR. No arbitrary long-output composition
   closure or PV₁ endpoint claimed.

Parameters remain N power of two, fixed exterior k, G=N^k,
M=N G, ell=log₂ M, field width w=|N+G|. Fixed finitely many
previous actual padded codes share the high regular tail from
row h=max irregular compact/odd-bridge row count onward, where
h=poly(ell). Every track contains exactly the same duplicated
parent integers N+G−2,...,N+h−1 on that tail. Arbitrary fixed
Boolean operations on aligned source symbols therefore reduce
to constant bit-symbol maps on its common tail; the low
irregular poly(ell)-bit prefix is explicit. Fixed finitely many
unitriangular states directly scanning these original tracks
can also be combined via block-diagonal state matrices and
short output predicates. This does **not** cover applying a
unitriangular scan to an arbitrary previous transducer output,
which need not have the regular tail.

## 2. Exact left cancellation for polynomial-grown U3 states

Write U3 state (a,b,c) for matrix entries (01,12,02), multiply
(a,b,c)(u,v,z)=(a+u,b+v,c+z+a v).
If F=P R where P=(p_a,p_b,p_c) is a known complete prefix and
F=(A,B,C) the full product, the remainder R has
    a=A−p_a,
    b=B−p_b,
    c=C−p_c−p_a b.
For nonnegative matrix factors these subtractions do not truncate:
A≥p_a, B≥p_b, C≥p_c+p_a b.
Cancel2698 verifies both exact cancellation and nonnegative
subtraction conditions for arbitrary native natural U3 entries.
This is a structural algebraic fact, not a pseudoinverse oracle.

To compute descending duplicated-parent range product for
[lo,hi], let Full(lo) be product over [lo,2^w−1] descending.
Let P=Full(hi+1) (identity if hi=max). Then
Full(lo)=P·Range(lo,hi) whenever lo≤hi+1 (identity for empty
boundary lo=hi+1). Use D2690 exact symbolic U3 block map
and single lower-boundary traversal from D2674 to compute
Full(lo) at variable address, then left-cancel fixed P by
the above three short subtractions and one constant
multiplication. For valid empty boundary exactly identity;
unneeded out-of-range masked evaluations may use fixed-width
arithmetic and do not supply output. This is O(w) block
queries versus previous O(w²) dyadic block partition. It uses
unitriangular group cancellation only; it does not apply to
arbitrary noninvertible finite-state transducers or arbitrary
semiring products. Counts and ordered pairs remain bounded by
O(H),O(H²) respectively with H=2wG, as in D2690; even the
full upper interval uses at most 2w·2^w=O(H) physical bits
for N≤G. Use O(ell)-bit count fields and twice-width pair
fields; prefix word state inside a dyadic block has count
≤w and pairs≤w², so evaluate its nine-coefficient symbolic
block polynomial with those narrow prefix variables. These
are genuine native short shifts/adds/multiplications.

Actual SlimTri compiler implements that cancellation and the
narrower widths, keeping correct signed differences via
fixed-width two's-complement subtractors (nonnegative exact
on valid addresses). Repeated-field top significant-row
handling, partial current field, and literal low irregular
prefix as in D2690. For a synchronized OR of two prior
codes, common high digits exactly unchanged, true low
OR prefix explicit, significant length common to both.
This gains a materially smaller actual circuit than D2690
generic U3 implementation: N16,G12 calibration 101,024
gates for the two-track optimized U3 table, whereas prior
single-track non-cancellation compiler used 348,040.
Overall asymptotic polynomial gate bound remains mathematical
with executable literal NAND compilation.

## 3. Actual order-bias notation source

A fixed noncommuting U3 scan with T0=(1,0,0), T1=(0,1,0)
maintains a=#zeros, b=#ones, p=#ordered 01 subsequences.
At each significant prefix length L, emit whether
2p≥a*b. Since b=L−a, use the equivalent nonnegative
comparison a*L≤2p+a², avoiding a native subtraction
primitive altogether. To process the actual numeric input c,
use c as notation clock and auxiliary fixed parameter c.
Let B=2^{2|c|}, acquired by checked formed clockAdd plus
smash. Pack state concretely as
    B*(B*out+p)+a.
The fields a,p are <B because a≤|c|, p≤|c|², and
|c|<2^|c|. Extract with actual lowT and msp.
Branch bit0 increments a; branch bit1 increments p by a
(previous zero count); emit using updated counts and
u.size+1, append emitted bit to out, repack. Bound at
recursive clock prefix y is B²*2^{|y|}. Final two msp
drop the two low fields. NativeOrder2698 uses exact
historical BinaryPVGrammarBits/Iteration/Compare and reuses
the literal low modulo formed recursion from D2430/D2554
(previously checked, not counted as new). Exact state cap,
literal branch evaluation, actual notation recurrence and
final Code1 evaluation checked. The standard count invariant
follows inductively from exact state packing extraction:
base a=p=0, branch updates as above, so this is precisely
U3 order-bias (no finite-state approximation). Actual
literal OR/physical clock composition status recorded at end.

## 4. Verification and scope

Native Python controls: 448 complete variable-range cancellation
comparisons against the earlier uncancelled symbolic range
algorithm on nonnegative noncommuting U3 maps. Three complete
actual two-code synchronized order-bias NAND reference tables
at N16/G12, N16/G15, N24/G26. Expected result in these small
cases independently computed by direct sequential scanning
the original physical code-byte OR. Ten sampled physical
rows each; these are small calibration output circuits
with their own larger output caps, not same-G witnesses.
Optimized native construction successfully fits actual
common G=2,097,152 at N=128,k=3,ell=28: third compact
output circuit 1,953,446 gates, legally padded to exactly
G. First two actual earlier code integers come from
constant-zero and constant-one compact replies padded to
that G, with distinct irregular prefixes. Their third
target is the significant-prefix U3 order bias of the
physical code-word OR, NOT of the circuits' truth-table
outputs. Four physical samples across first two replies
and six third-output samples including low-prefix
boundary/end/random high-tail positions. Large expected
sampled values use the original independent uncancelled
symbolic interval algorithm after exact actual low prefix
and top-row treatment; the earlier small complete tables
validate against direct complete scans. No full large
2^ell-address table materialized or claimed.
40 physical samples total and 448 numerical interval
comparisons = 488 counted checks, plus three complete
small reference tables.

Byte-stream little-endian packed field evaluator matches
actual D2634 numeric codec (small original pack equality;
prior D2658/D2674 byte evaluator cross-checked against
original). Large same-G gate cap is finite and verified,
not merely extrapolated. Generic finite proof-source
obstruction remains restricted to directly scanned padded
reply clocks and specified operations. It does not cover
arbitrary composed Herbrand/KPT source, general PV
notation recursion, or actual bare PV₁ independence.
No push.

Literal formed composition: NativeOrder2698 additionally defines
actual orLoop, a bounded notation recursion over the physical
clock, reading the two prior code integers at each prefix index
by historical bitCode, accumulating their bitwise OR with
actual smash of the shorter clock prefix. orLoop_exact checks
that exact standard numeric recurrence. fullClock_length
checks actual physical clock from n,g has precisely
2*(n.size+g.size).size*g.size bits. multiOrderSource_exact
then verifies the actual formed Code5 on (t,n,g,c0,c1)
applying the previously checked orderCode to the exact
literal OR word. This is the actual source term used by the
optimized same-G controls, not an assumed external oracle.
The two-field count/pair state bounds guarantee no truncation
in each step; extraction lemmas pack_div and pack_low verify
exact decoding and ordinary arithmetic induction establishes
the intended count semantics. Whole compiler gate complexity
and generalized fixed-state compositions remain mathematical.

Final exact verification: 12 clean actual historical
NativeOrder2698 printed endpoints, including output_bound
and actual multiOrderSource_paid. Thus the physical-clock
composition has the paid target cap verified in the literal
formed numerical semantics, not only inferred from the
native example. Two standalone Cancel2698 exact natural
cancellation endpoints. Total 14 principal printed reports,
ordinary Lean axioms only, no sorryAx, no additional axioms.
All 488 controls pass. The general compiler and semantic
count induction remain mathematical/actual executable, not
an arbitrary-source Lean completeness theorem.
