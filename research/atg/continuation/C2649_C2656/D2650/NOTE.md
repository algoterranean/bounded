# D2650 — multicoded-reply affine normalization

## New finite source theorem (restricted KPT)

Fix k≥1, bit-address width ell with M=2^ell=N^(k+1) along the
power-of-two N progression, G=N^k and actual parent field width
w=|N+G|, B=2^w. Let c_1,…,c_r be actual previous padded reply code
integers with exactly G NAND gates, obtained by the D2634 deterministic
padding from compact circuits of poly(ell) gates. This includes the
odd-padding three-row bridge before duplicate-parent NOT pairs.
Let nonnegative integer weights a_1,…,a_r have sum A bounded by
poly(ell), A>0. We may choose the weights from the actual reached
transcript; no uniform construction of the choice is needed in this
finite refutation lemma. Then the literal M-bit word
Y=Σ a_j c_j, if Y<2^M, admits an actual compact NAND circuit of
poly(ell) gates on the ell low address inputs (and N−ell unused inputs).
Consequently it admits an exact G-gate padded preimage of the literal
D2626 prefix generator for all sufficiently large N. This removes
D2642's one-short-addend restriction for arbitrary positive affine
combinations of **actual prior padded reply words**, including sums of
two physically long and entirely different reply code integers.
For a fixed finite KPT source comprising previous D2642 allowed
operations plus these affine nodes, the same induction of constructing
all-refuting histories applies. Fixed finite compositions may depend
on code words from earlier rounds; the low block grows polynomially
when compact history circuits have polynomial size. This is still
restricted reached-source normalization, not an unrestricted
Herbrand/KPT proof of PV₁ nonprovability, and it does not invoke P≠NP.

## Proof

1. Choose h equal to twice the largest irregular compact/odd-bridge
row count. Then every code has the exact decomposition c_j=B^h T+r_j,
0≤r_j<B^h, because every subsequent field of row i is N+i−1
(D2642 ActualTail, D2634 Packing). The tail's ordered digits, from
field h to field 2G−1, satisfy d_f=N+floor(f/2)−1 and are increasing
in the weak sense. Thus Y=A B^h T+r, where r=Σ a_j r_j. The low
residue is r mod B^h; its bit length at most wh=poly(ell), and the
incoming high carry c0=floor(r/B^h)<A. Lean verifies direct
affine_pair_split and scaleDigits_pack for the exact radix layout.

2. For the common tail define c_{f+1}=floor((A d_f+c_f)/B).
Then 0≤c_f<A for every field, because d_f≤B−1. If one carry step
is nondecreasing, all later steps are nondecreasing by monotonicity
of integer division and monotonicity of d_f. Thus the carry sequence
initially strictly decreases (possibly empty), then weakly increases.
Its strict transitions number ≤2(A−1): the descending and ascending
segments each telescope in the range [0,A−1]. Formally Lean
bounded_changes uses a finite earliest-nondecreasing index and
telescoping counts, with no appeal to asymptotic estimates.
The tail result digits are (A d_f+c_f) mod B, with one final carry
above field 2G−1. Packing these digits and final carry yields exactly
A T+c0, as proved by scaleDigits_pack by radix recursion.

3. Compile a bit at index i: D2642 restoring division by w finds
field f and remainder j; the parent digit N+floor(f/2)−1 is computed
by an actual little-endian constant adder. Each of ≤2A−1 maximal
constant-carry intervals has endpoints in [h,2G] whose addresses
take O(ell) bits. The carry vector is the OR of the corresponding
guarded constant bits. Obtain A times the parent digit through A
ordinary ripple adds, add the carry, and select its jth bit using
literal remainder equalities. Guard by h≤f<2G. Outside this tail,
compile the low residue by explicit address-equality ORs and final
carry bits similarly. Since A, wh and w are poly(ell), the whole
netlist has poly(ell) gates. The endpoint list can be obtained by
actual deterministic scanning, as in the code; this is not a
poly(ell)-time uniform generator of the endpoints, nor is such a
generator required by the finite existential KPT counterexample.
For fixed positive A the number of runs is constant. This proof also
allows transcript-dependent polynomial-magnitude coefficients.
The condition A<B used by the executable is automatic eventually
as B≥G=N^k; the mathematical carry bound holds without it.

4. By actual duplicate-parent D2634 padding, any output of this
compact circuit acquires exactly G gates and legal parent indices,
preserving the output truth table. Since G grows exponentially in
ell, every fixed polynomial gate bound eventually fits G−2.
All actual code bits are then available to subsequent source terms.
This proves finite all-refuting transcript existence for this
specified class, extending D2642. It does not normalize arbitrary
products of two long words, arbitrary sums of unrelated words,
or arbitrary proof-supplied PV functions.

## Verification

CarryTail2650.lean verifies the actual bounded carry recurrence,
monotonicity, persistence, initial downward property, and exact
transition count (six printed axioms checks). ScalePack2650.lean
verifies radix reconstruction and length, affine code pair splitting
(three checks). All nine checks use only ordinary Lean axioms
(propext, Quot.sound and Classical.choice where needed); no sorryAx.
The executable compiler reuses historical D2634 physical NAND
encoding/evaluation and D2642 restoring division, guard and add
routines. Overall gate construction and scope are mathematical
proofs with actual controls, not a fully Lean-certified compiler
or a bare PV object-language derivation. No push.

Actual controls: 12 affine transforms over three small native
calibrations, all exact full reference tables checked; 288 sampled
physical rows there. In the same-budget three-response calibration,
N=24, ell=20, G=16,384, the first two literal code replies solve
constant 0 and constant 1 proposals respectively, and the third
target is the **numeric sum of the first two actual code integers**.
The compact third circuit uses 6,054 gates and pads to exactly the
same G; 81 sampled physical checks across three replies pass.
369 total sampled physical checks; largest carry-transition count
among small calibrations is eight, third source one. This tests
literal actual code sums, not a sum of the two truth-table outputs.
The large fixture samples addresses, not the entire 2^20 table.
A further short nonnegative constant additive offset is covered by
the existing D2642 short-adder result, subject to its paid bound.
