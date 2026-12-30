# D2658: all recursion-free actual formed KPT source arithmetic admits compact preimages

## 1. Precise target and new statement

The finite KPT challenge for the literal D2626 paid NAND prefix map
uses a fixed exterior k≥1, G=N^k gates, M=N^(k+1) prefix rows along
power-of-two N, and address bit length ell=log2 M. Replies are actual
packed parent-code integers (width w=|N+G|, two fields per row), not
truth-table outputs. The previous D2650 result allowed fixed/poly(ell)-
magnitude positive affine combinations of actual replies, but not
arbitrary multiplication or addition of two long unrelated expressions.

**Theorem (straight-line source normalization).** For every fixed
finite number of proposal rounds, if the proposal is given by a fixed
recursion-free expression of the actual historical formed Code/Term
language on input length markers, actual previous replies, and
arbitrary additional polynomial(ell)-bit scalar subterm outputs,
and the proposal word is within the paid prefix cap 2^M, then there
is an exact all-refuting transcript of G-gate actual legal NAND
replies for every sufficiently large N. This includes arbitrary
nested + and × of such long words, succ, msp, len, smash, and
composition. Any notation-recursion calls at reached nodes whose
actual result is polynomial(ell) bits may be treated as the short
scalar subterm outputs. Their evaluation is external, not assumed
efficient in ell. If a notation recursion returns long data, the
theorem does not apply absent a separately established representation
of that output. No claim that arbitrary PV₁ proof witnesses can be
normalized in this way. The finite refutation construction does not
assume P≠NP. It strengthens the obstruction to restricted proof
sources for the D2626 dWPHP route cited there; by itself it is not an
unconditional resolution of Oliveira 5.3.

Define sparse rational resources: a sequence X(N) has a representation
X=P/D, where D>0 odd has polynomial(ell) bit length and
P=Σ_{i=1}^s c_i 2^{e_i}≥0 is divisible by D, with s,
bit lengths |c_i| (signed coefficients), and bit lengths |e_i|
bounded by polynomials in ell. Neither P nor X is required short:
their bit lengths may be 2^{poly(ell)}. Constants and denominator
may depend on the actual finite transcript. No uniform short-time
construction of those constants is assumed or required. This class
contains prior padded reply code words and is closed under every
nonrecursive primitive in the historical formed language; every
paid M-bit member has a compact polynomial(ell) NAND address
circuit, proved below.

## 2. Actual prior native code rational form

Set B=2^w, R=B². If h is the number of irregular compact/odd-bridge
rows before deterministic NOT-pair padding, then actual D2634/D2642
packing yields
  c = r + R^h(1+B) Σ_{i=0}^{G-h-1}(u+i)R^i,
where r is the true low 2wh-bit residual and u=N+h−1. Both parent
fields in each later padded row are the previous row's wire, which
has exactly index N+h+i−1. Thus (1−R)^2 times the staircase sum is
  u+(1−u)R−(u+L)R^L+(u+L−1)R^{L+1},
L=G−h.
The denominator (R−1)^2 is odd, short O(ell) bits. The rational
numerator has exactly five signed shifted blocks, with coefficients
short (including D*r, since h=poly(ell)); each shift is an explicitly
specified integer of O(ell) bit length. The four-term identity is
Lean checked by actual integer recurrence and polynomial ring
normalization. This uses literal previous code integer values,
not a simulation of their output truth tables. Input markers
2^t−1 are two-term signed sparse blocks and short scalars one term.

## 3. Closure under the actual formed arithmetic language

Sum and product of two sparse rational expressions: use denominator
product (still odd, small bitlength) and, respectively, two
coefficient-scaled block lists or pairwise term products with
added shifts. The term count is additive or multiplicative and
coefficient/exponent bit lengths remain polynomial under every
fixed expression tree. Lean verifies the clearing-denominator identities.

Short result lemma: P has at most 1+max_i(e_i+|c_i|)+ceil(log2(s+1))
bits, and D≥1, so the bit length of X is at most 2^{poly(ell)}.
Thus len(X)=|X| itself has poly(ell) bits. Then smash(X,Y)=2^{|X||Y|}
is a one-term sparse block whose exponent has poly(ell) bits.
Successor is addition of 1.

msp(X,t)=floor(X/2^t) requires exact truncation, not field-wise
truncation of X's sparse rational numerator. By the signed-gap
lemma below P has polynomially many one-runs (lo,hi), each expressed
as 2^hi−2^lo. Truncate these at t to get exact P'=floor(P/2^t)
using the two terms 2^{hi−t}−2^{max(0,lo−t)} for hi>t.
This is still sparse and retains polynomial exponent bit length,
even if t itself is huge (then the result is zero).
Let r=P' mod D be a genuinely short integer; the exact
msp(X,t)=(P'−r)/D follows from commutation of natural floor divisions.
Add −r as one signed coefficient. No claim of uniformly
poly(ell)-time access to arbitrary actual t or r is needed; once
selected their bit lengths are certified. The executable computes
r from sparse terms modulo D via modular exponentiation.
Thus every fixed recursion-free expression has the representation
by induction, including actual formed composition/term application
(its arity and tree are fixed). Inputs can differ at each N and
through earlier transcript choices.

## 4. Signed-gap normalization

Write each coefficient in signed binary, emitting at most s source
bits of absolute column sum ≤s at each position, and at most
S=Σ_i popcount(|c_i|) positions altogether (polynomial in ell).
Columns can be arbitrarily far separated, but carry recursion is
C_{j+1}=floor((C_j+u_j)/2), emitted bit = (C_j+u_j) mod 2.
Carry starts 0 and remains in [−s,s] by the exact signed division
bounds. In a column gap u=0, repeated floor halves stabilize at
0 or −1 after ceil(log2(s+1)) steps (Lean signed carry and
halve_stabilizes). The rest of the gap then consists entirely of
zeros or ones. At each event position and the bounded stabilization
prefix of every gap we emit only polynomially many individual bits;
the entire remaining gap needs only one possible one-run.
Above the final support position, because P≥0 final carry is
nonnegative (if it were negative the finite emitted residue could
not pay even one next-place unit); it terminates within the same
logarithmic number of bits. Consequently total number of disjoint
one-runs is polynomial(ell), with endpoints of poly(ell) bit length.
The actual implementation fast-forwards stable gaps, uses Euclidean
division even for negative carry, and verifies exact reconstruction.
This is not assuming polynomially many ones; some runs may have
exponential length.

## 5. Actual address circuit, arbitrary long-word multiplication included

For given j<M let x=floor(P/2^j), Q=floor(X/2^j)=floor(x/D).
Because D odd,
  Q mod2 = (x mod2 + (x mod D) mod2) mod2.
Let e=x mod2, the bit j of P; it is 1 exactly when j lies in a
one-run. For a run (lo,hi), its contribution to x mod D is 0 when
j≥hi, 2^{-j}(2^hi−2^lo) when j<lo, and 2^{-j}2^hi−1 when
lo≤j<hi, where inverse and all terms are modulo D. Sum these:
  x ≡ 2^{-j} C(j) − e (mod D).
C(j) is constant on every interval cut by the one-run endpoints:
all above-j runs contribute their fixed modular power differences,
and at most one crossing run contributes 2^hi. Constants are
short in [0,D). If D=1, simply use e. Otherwise choose C and e
by interval guards on the ell-bit address, compute 2^{-j} mod D
with repeated squaring of the fixed modular inverse of 2 and
ell controlled modular multiplications, then r=2^{-j}C(j) mod D.
Final quotient bit equals r mod2, except r=0,e=1 gives 1.
Lean checks exact odd-denominator quotient parity, modular stripping
given the inverse, and final subtract-one case split. All modular
multipliers and reductions act on words of poly(ell) bit length.
The actual compiler implements ripple addition, shift-and-add
multiplication and D2642 restoring division for remainder. Each
has polynomial gate complexity in operand width. Interval endpoints
greater than M are clamped in the table domain, not output truncated;
large constants modular exponentiation uses their binary lengths.
Thus the number of NAND gates is polynomial(ell), not the physical
bitlength of P or X. All gate parents legal by the existing D2634
DAG constructor; exact multiple-of-G padding same as D2650.
The controller's powers of 2 modulo D exist by oddness; their
computation need not evaluate N or P as a bit table.
The proof is mathematical with executable actual NAND compilation;
the whole modular compiler is not a machine-checked Lean theorem.

## 6. Finite transcript consequence

At initial round every listed input family is sparse rational. Given
each previous compact circuit padded to exactly G gates, Section 2
gives the representation of the actual reply integer. The next
fixed source arithmetic term remains sparse rational, and if its
final value is within the target cap 2^M, Section 5 yields a compact
preimage with poly(ell) gates. Since G grows exponentially in ell,
its padding budget is sufficient asymptotically. Finite induction
over the fixed number of KPT moves gives a transcript in which
every proposed value has an **actual admissible** code preimage.
Intermediate words may exceed prefix cap, since their sparse
representation only requires exponent bitlength polynomial(ell).
This is a strong proof-sensitive source restriction; it says that
any successful arbitrary-source argument under the same collection
must exploit long-output notation recursion or another nonallowed
input/operation, not merely nested arithmetic. It says neither
that genuine general KPT sources necessarily have the restriction
nor that all full PV₁ counterproofs are ruled out.

## 7. Verification and scope

Four arithmetic Lean modules: SparseGeom (4), SignedGap (3),
QuotientBit (5, one axiom-free), ModularStrip (2, including explicit inverse of two). Total fourteen
clean printed audits, no sorryAx or nonordinary axioms. SignedGap
proves actual finite halving stabilization and signed carry bound.
SparseGeom is the direct integer four-term geometric identity plus
standalone denominator clearing. Controls: 200 exact random signed
sparse normalization checks, 300 actual numeric primitive closure
checks; two actual native long-long expressions (product and
quadratic expression) compiled and their complete 512-row reference
tables compared with the exact literal previous padded code integer
arithmetic, not the circuits' output truth tables. First compiler
771,428 gates, second 4,687,830; 8 exact physical byte-packed sampled
evaluations each, plus 10 original reply output checks and 25
original-versus-streaming field-code evaluator controls (51 total).
The large compiled netlists use an independent streaming
little-endian packed-field reader of the identical historical layout,
cross-checked against the original D2634 numeric pack and evaluator
on calibration cases. This avoids quadratic big-int shift overhead.
These fixtures deliberately use larger output caps than the original
small G=15, not a same-budget transcript witness. The asymptotic
poly(ell) gate bound proves eventual same-budget feasibility; no
feasible threshold estimate or empirical full large-budget run is
claimed. No external algorithm oracle or hidden source proof.
No push.

Actual historical syntax adapter now also PASS: NativeStraight2658
imports BinaryPVFormation from the exact historical archive. Its
mutual straightCode/straightTerm predicates admit each actual base
constructor, compose and application/variables, but reject notation.
The two printed theorems straight_preserves/straightTerm_preserves
verify by actual structural induction over these formed syntax trees
that any class of indexed numerical families with the listed seven
closure properties is preserved by the literal historical evalCode/
evalTerm pointwise. This is a genuine syntax/semantics bridge to
the new class; the quotient representation and circuit bound above
establish those closure properties mathematically, not as an
instantiated Lean Closed proof. No hidden completeness of arbitrary
PV proof-term extraction. Total sixteen principal printed axiom checks
across five modules, including the fourteen arithmetic and two actual
historical adapter checks.
