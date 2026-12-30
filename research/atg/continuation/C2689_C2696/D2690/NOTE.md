# D2690 — unbounded triangular affine state on literal padded reply codes

## 1. New source class and significance

Use the actual D2626 proof-sensitive NAND prefix setting:
N power of two, fixed exterior k≥1, G=N^k, M=N G,
ell=log₂ M, parent width w=|N+G|. An actual earlier reply
c is obtained by padding a poly(ell)-gate circuit to exactly
G gates using D2634 deterministic duplicate-parent padding.
The low irregular part of c has h rows, h=poly(ell),
hence P=2wh=poly(ell) bits. Reading the high regular tail
of the actual packed code from high to low, fields are the
w-bit representations of descending parent integers
N+G−2,...,N+h−1, each twice. This is a statement about the
literal reply code integer, not its output truth table.

**Theorem (fixed unitriangular affine-state scan).** Fix a
dimension d and fixed nonnegative integer upper unitriangular
transition matrices T_0,T_1 (ones on diagonal, zeros below).
Start from a fixed nonnegative short row state and update
by the corresponding matrix for each bit of the previous
literal padded code. Emit at each prefix any bit obtained by
a fixed polynomial-time predicate on the current state
and/or prefix length (and fixed short parameters). Then this
long output word has a polynomial(ell)-gate NAND address
circuit and admits an exact G-gate padded preimage for all
sufficiently large N. Affine translations are included by
a fixed homogeneous state coordinate; state need not take
finitely many values. This subsumes ordinary unbounded counts
of zeros/ones, and noncommuting counts of ordered bounded-length
subsequences (concrete two-letter U3 example below). Matrix
transition class is fixed triangular, not arbitrary integer
matrices, state-dependent selection of unbounded transitions,
or arbitrary long-input FP predicates. Nonnegative entries
avoid hidden signed arithmetic; signed fixed entries could
be treated separately with signed short circuits but are
not claimed in the native controls.

Unlike D2674-D2682 finite-state scans this genuinely uses
unbounded state: running majority on arbitrary words is not
a finite-state letter-to-letter operation (its last bit tests
whether ones≥zeros), and its count grows with the physical
clock. The new compactness result uses algebraic state structure
and literal native padding, not finite transformation enumeration.
The actual formed prefix-majority Code is verified below.
The general theorem's output predicate is ordinary P on
**short state words of O(ell) bits**; it is not assumed P on a
succinct exponential truth table. Thus polynomial-size
ordinary Boolean/NAND circuits for such short predicates
are legitimate by standard Cook simulation; the concrete
native compiler uses direct bit arithmetic and comparisons.

## 2. Weighted polynomial replacement for finite monoid enumeration

Let A be an upper unitriangular matrix representing an arbitrary
fixed prefix of the w-bit parent field. For d' remaining suffix
bits define P(d',A) as the actual transformation product of
each possible suffix in descending binary order, with common
prefix A, each word transformation performed twice:

    P(0,A)=A·A
    P(d'+1,A)=P(d',A T_1) · P(d',A T_0).

This is the literal duplicate-field block recurrence, exactly
the product justified in D2674's checked monoid block proof;
here the transformation monoid is infinite. The key new point
is that the map A↦P(d',A) need not be a table over unbounded
numeric A.

Assign variable A_ij weight j−i for i<j. Treat diagonal ones
and zero lower entries as constants. Each upper entry (i,j)
of a unitriangular product is a sum through intermediate k;
a product of terms of weights ≤k−i and ≤j−k has weighted
degree ≤j−i. A↦A T_b substitutes weighted-degree bounded
linear expressions with constant terms, preserving that bound.
Thus pointwise multiplication of such matrix-valued polynomial
maps and pullback A↦A T_b both preserve weighted degree ≤j−i
entrywise. P(d',A) satisfies this by induction. For fixed
d, the number of variables, allowed monomials and per-entry
degree are bounded constants independent of d'. This is the
replacement for D2674's finite-state transformation table.

Coefficient bit bound: expand the product literally as a product
of unitriangular matrices, with variable A factors and constant
T_b factors. There are at most 2^{d'+1}(d'+1) such factors
(up to whether suffix length zero), each I+strict-upper
matrix. In any entry, a nonzero product of strictly upper
parts uses at most d−1 selected factors, with finitely many
intermediate index sequences. All integer coefficients are
nonnegative, and each variable A insertion has coefficient one,
while T_b constants are bounded by a fixed C. The sum of
absolute coefficients is bounded by a fixed polynomial of
degree at most d−1 in the number of factors (times fixed
dimension/C factors). So each coefficient has
O(d' + log(d'+1)) bits, with constants depending on d,T.
Precompute P(0),...,P(w) by symbolic substitution and matrix
multiplication on a constant number of such coefficients:
only polynomial in w arithmetic on O(w)-bit numbers,
rather than 2^w enumeration. This proof uses fixed d and
strictly upper nilpotency; it does not generalize to arbitrary
matrices whose coefficients may grow exponentially in 2^w.

**Concrete U3 checked symbolic schema.** For a 3×3 matrix named
(a,b,c) = (entries 01,12,02), multiply by
(a',b',c') via (a+a', b+b', c+c'+a b').
The polynomial map has nine coefficients:
first coordinate aa*a+a0; second bb*b+b0;
third cc*c+ab*a*b+ca*a+cb*b+c0.
Triangular3.lean verifies exact base square, arbitrary pointwise
product, arbitrary pullback A↦A T, and recursive compile_exact
with this nine-coefficient symbolic schema for **all** natural
entries and any block length. No monoid finite cardinal
premise, no assumed recurrence state simplification. The
general d weighted-degree and coefficient estimates are
mathematical proofs, not Lean-polynomial library generalization.

## 3. Actual bit-address circuit construction

Use the dyadic interval decomposition and boundary-path
partial block product from D2674/D2682. Evaluate the symbolic
map P(d',A) on the currently queried variable prefix
transformation A via the fixed polynomial over short
numeric state entries instead of finite table lookup.
All entries of an actual complete/partial product over L
bit positions are bounded by a fixed polynomial in L by
nilpotent expansion, hence O(ell) bits for paid H=2wG.
The boundary-path accumulators and even irrelevant masked
full dyadic blocks remain polynomial in H (at most O(wB)
bits scanned, B=2^w≤4(N+G)≤8G eventually), so a common
constant times ell width suffices; fixed-width low arithmetic
is exact on all relevant paths. Actual short ripple
adders and shift-and-add multipliers give polynomial(ell)
gates. For each output address j, find row/field and
offset via D2642 restoring division. Compose products of
completed higher rows, then process one high duplicate
if needed and remaining bits of marked parent field to
the offset. The standard significant binary clock may skip
initial leading zeros in the top field: explicitly process
only the significant top field and its lower duplicate,
then apply the regular block formula below that top row.
The actual top row is just O(w) bits, so its output can
be separately compiled. The low irregular prefix receives
the true state after the full regular tail and is scanned
explicitly over P=poly(ell) bits. Guard high output by the
actual significant input length. These are actual arithmetic-
state computations on the source code, not arbitrary circuit
operations applied to unrelated prior output truth tables.
Total gate count polynomial(ell), eventually <G−2 and exact
D2634 identity padding yields the common G preimage.
A fixed finite sequence of these source rounds (on previous
actual padded reply code clocks) is therefore invertible
by genuine finite all-refuting transcripts in this specified
class. Arbitrary compositions with D2658/D2682 output
streams require additional state closure, not asserted.

## 4. Concrete unbounded prefix majority native source

At each significant input prefix of the actual prior code c,
count ones and emit whether twice the count ≥ prefix length.
Maintain packed state = B*output + count with B=2^|c|.
The count is at most |c|<B. Historical formed binary notation
uses c as recursion clock and a fixed copy of c as auxiliary
parameter; h0/h1 update count by 0/1, emit via actual leT
comparison using prefix size +1, append that output bit
in the high field, and keep low count. Actual cap is
2^{|c|+|y|} at prefix clock y. Final msp by |c| drops
the low count field. PrefixMajority2690 imports historical
BinaryPVGrammarBits/Iteration/Compare and reuses the
literal already proved D2430/D2554 low-bit formed recursion
source (not counted as new audit). It provides actual Code1
majorityCode, with exact packed update, bounded state and
actual standard notation execution, not a hypothesized
arbitrary efficient simulator. The new source term can
be directly applied to earlier actual reply c.

Concrete cheaper NAND compiler: for a parent p, F(p)=sum
of popcounts of integers 0..p. Each bit column j contributes
floor((p+1)/2^{j+1})*2^j + max(0,(p+1) mod 2^{j+1}−2^j).
This identity follows by enumerating complete length
2^{j+1} periods of the bit column and final partial period.
Calculate it using short unsigned bit slices, shifts,
addition and mux; no loop across p. Completed higher
rows have count 2(F(pmax)−F(p)). Current parent field
contributes count of bits above/in offset b and additionally
whole parent popcount if scanning its low duplicate.
Compare twice resulting count with c.size−address; high
leading zeros do not affect count and length uses actual
significant size. Low irregular bits counted explicitly.
This is actual short bit-arithmetic native circuit construction.

## 5. Concrete noncommuting U3 source test

T0=(1,0,0), T1=(0,1,0) in exact U3 notation maintain
counts a=#0,b=#1,c=#ordered 01 pairs (when appending 1,
increase c by a). Emit bit 2c≥a*b at each significant
prefix, an ordering bias rather than simply bit-count.
These matrices do not commute. The actual TriCompiler
uses the nine-coefficient symbolic block products, variable
lower range boundary path and actual finite-width NAND
shift-add multiply/add circuits. In this native compiler
W=2ell+7 bits suffices for all such products: counts ≤
O(H), ordered pairs ≤O(H²); masked full-width parent
range at most 2wB and B≤4(N+G). One small complete
256-address actual order-bias output table passed and eight
physical byte-packed samples from its exact 348,040-gate
literal NAND circuit passed. This is an independent
standard direct sequential U3 scan comparison, not a
verification only of the symbolic recurrence against itself.
This calibration requires more gates than its toy G;
not counted as same-budget transcript. The generic polynomial
bound is asymptotic, and no actual formed Code for this
order-bias transducer is newly kernel checked; the concrete
actual formed source endpoint is prefix majority.

## 6. Scope and verified controls

There is no claim that arbitrary notation recursion has
unitriangular transition structure, or that an arbitrary
extracted PV₁ proof supplies only such source terms. The
new theorem is a wider explicit source-restriction class
and positive compact construction, not a bare PV₁
unprovability result, independence theorem, or Oliveira 5.3
resolution. D2666/D2674 conditional complexity barriers remain
for unrestricted composition and unrelated truth-table input.

Python: 411 exact symbolic U3 evaluations (range and arbitrary
prefix matrix) vs explicit duplicate-field sequence products,
coefficient maximum 25 bits across these finite calibrations;
three complete majority reference tables using literal previous
code integers, 39 small physical byte-packed samples.
Genuine same-native-budget example N=256,G=65,536,ell=24:
first proposal constant-zero solved by actual padded code;
second is the literal actual prior code's significant-prefix
majority output, not a transformation of its truth-table.
The compact majority address circuit uses 34,412 gates,
padded to exactly G; 34 physical samples across both replies,
including low irregular boundary, significant size and
random high-tail addresses. Expected output independently
computed by one full standard scan of actual source bits.
Combined majority samples 73. Additional noncommuting U3
complete table and eight physical samples as above.
Total 492 counted numerical and physical controls (411+73+8),
four complete native tables in addition. Byte-stream packing
matches actual historical little-endian field layout, with
numeric pack equality on small tests and prior D2658 direct
codec cross-check. No push. Final Lean receipt counts below.

An exact limit of the symbolic proof technique: if the diagonal
of the prefix transformation is free rather than fixed at 1,
even dimension one with T0=T1=1 gives block map
P(d',A)=A^{2^{d'+1}}, by the same duplicate-word recurrence.
Its polynomial degree is exponential in d', so the fixed
weighted-degree schema is genuinely unavailable in that
non-unitriangular setting. Likewise constant transition diagonal
greater than one can create exponential-magnitude state in the
number of processed bits. Neither observation proves such a
particular bit-address map hard; it specifies where the new
short-state/symbolic argument stops.

Final verification: four printed Triangular3 identities and
eleven printed actual historical PrefixMajority2690 identities,
all clean (ordinary propext/Classical.choice/Quot.sound only),
no sorryAx or additional axioms. Total 15 principal audits.
The final actual Code address theorem is exact:
for every c,j,
  (evalCode majorityCode c).testBit j
    = decide (c/2^j≠0 ∧ (c/2^j).size≤2*ones(c/2^j)),
where ones is the actual recursive population count. The low
packed state is verified equal to that count, and output
shift/skip and prefix comparison are verified. This closes
the actual standard formed notation syntax and bit semantics
for majority, including leading-zero/significant-length
issue. General d symbolic compiler is proved externally
as described; exact three-dimensional weighted polynomial
compiler verified; ordered-bias native circuit controlled
but not a newly verified formed Code. All controls passed.
