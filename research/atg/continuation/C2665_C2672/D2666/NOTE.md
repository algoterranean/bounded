# D2666 — exact long-output notation counterexample to sparse rational closure; periodic extension

## 1. New obstruction (actual KPT source)

Set N=2^r, G=N^k, M=N G, ell=log₂ M as in D2626/D2658.
The input length markers t,n,g have |t|=M, |n|=N, |g|=G.
Consider the following one actual formed notation recursion:
base 0, same even/odd branch z ↦ 2^N z+1, internal bound
b(y,n)=2^{|y|N}, so the result after processing g is

    S = 1+2^N+2^{2N}+...+2^{(G−1)N}.

This is a single fixed formed Code3 proposal ignoring t. The shift
multiplier is exactly actual smash(n,1), the bound is smash(n,y).
BinaryPVIteration.iterCode uses actual binary notation clock and
verified capValue recursion, not a loop of g numeric magnitude;
only |g|=G steps. NativeSpaced2666 defines the literal Code
using the historical syntax, step and bound.

**Theorem.** This first-round source is paid (S<2^M), admits a
poly(ell)-gate genuine NAND preimage, but is not in the sparse
rational representation class of D2658. Thus that invariant cannot
be closed under even a single very simple long-output notation
recursion, despite full closure under all nonrecursive formed
primitives.

Proof: radix B=2^N. For every 0<D<B, the radix digits of D S
are exactly D, repeated G times, without carry. If D is odd
and D<2^{N−1}, every digit has first bit one and last bit zero.
Therefore D S has at least G disjoint one-runs, and at every
interior block boundary the preceding bit is zero and next one.
SpacedDigits2666 verifies exact packed digit recovery and these
actual numeric run-start bits, not merely a counting surrogate.
If S possessed a D2658 representation P/D, then D was odd and
bit length polynomial in ell; since N grows exponentially in
ell, eventually D<2^{N−1}. P=D S must have at least G runs.
But D2658 signed-gap normalization proves any sparse numerator
with polynomial(ell) many signed coefficients of polynomial(ell)
bit length has at most polynomial(ell) one-runs, regardless of
how large its shifts are. Contradiction. This is an asymptotic
obstruction to the exact resource-class invariant, not to arithmetic
tensor representations in general.

In contrast, the output address j<M has bit one exactly when
j mod N=0. N is power of two, so test the low r address bits
for being all zero with O(r) actual NAND gates; D2634 padding
fits G eventually. This verifies the **distinction** between
sparse rational arithmetic and small address circuits: the
counterexample is easy within the compact circuit class. It does
not exhibit a failed KPT inversion, much less PV₁ unprovability
or proof. It shows a concrete need for a new invariant permitting
long periodic denominators or periodic address structures.

## 2. Positive extension: arbitrary repeated blocks

For a paid arbitrary N-bit word v<2^N, replace +1 by +v
in the step z↦2^N z+v. Exact result is v S, again capped by
2^{N|g|} at all stages. Its bit j below M is exactly
v.testBit(j mod N); radix digit arguments prove this without
assuming v short or its numeric magnitude small. Thus given
any compact address circuit for the *entire* one-block v, a
fixed repeat loop preserves compact addressability: for N power
of two wire its input address from the low log₂N bits and
ignore high bits. For arbitrary N the D2642 actual constant
restoring divider computes the remainder in polynomial-log
gates and then feeds the block circuit. Fixed compositions of
such loop outputs with further repeated-block loops remain compact
by actual address remapping; we do not assert closure under
arbitrary subsequent long multiplication, since that proof in
D2658 depended on the now-invalid sparse rational representation.
The repetition operation may include a block of actual prior
reply material or an already established compact word, not
arbitrary unresolved proof-supplied values.

NativeSpaced2666 supplies actual repeatCode with g,n,v arguments,
a seed of zero, same even/odd update and paid bound. Standalone
SpacedDigits2666 verifies the exact cap, scaled repeated-digit
formula, and all j<M address semantics for arbitrary v. This
is a true long-output notation class, not a short-result black box.

## 3. Limitation of universal compact normalization: E circuit-bound consequence

There is a more fundamental barrier separate from the spaced-word
example. For any language L in E=DTIME(2^{O(l)}), define a
fixed uniform ordinary unary-paid source at each marker t:
let m=|t|, take l=log₂m on the power-of-two progression, and
produce the word of m ordinary bits whose jth bit is whether
the canonical padded l-bit representation of j is in L.
For off-progression m one may use the largest l with 2^l≤m,
fill unused positions with zeros. Its presence and bit predicates
on the actual ordinary self-delimiting tuple are in P: the
paid t field has m bits, membership time 2^{O(l)}=poly(m),
and input j outside m is rejected. Word length m is at most
physical paid tuple length. This applies even to SAT on the
l-bit address descriptions. The prior **checked actual**
G2444.TupleWords.tuple_word_formed compiles these two ordinary
P tuple deciders and their ordinary polynomial output cap into
an actual historical formed marked output term. The checked
D2458.WRepRepresented2458.unmarkTerm_exact removes exactly the
terminal high marker via formed msp and lowT; composing yields
one actual Code3 source (t,n,g), ignoring n,g. No new assumed
compiler completeness or external model interpretation is needed
for this standard-source existence; this is an external reduction
using the already checked compiler theorem (not independently
replayed this cycle).

Consequently:
* If every fixed actual formed first-round source on the canonical
  t,n,g markers admitted a polynomial(ell)-gate preimage for all
  sufficiently large N, then every L∈E would have polynomial-size
  nonuniform Boolean circuits. Even though ell ranges over multiples
  of k+1, pad input lengths to a multiple with constant overhead
  positions (including a fixed-size discarded-padding-count tag) and define a uniform padded E language for each original
  L; restrict the resulting circuit to the canonical padding and
  unused high N−ell input address wires. Finitely many small lengths
  can be handled separately. Thus unrestricted compact invariant
  would imply E⊆P/poly, a consequence contrary to familiar
  conjectures of exponential circuit hardness in E. This is only
  a conditional obstruction to that compact strategy; E⊄P/poly
  is not established here.
* If one requires merely exact G-gate preimages for this whole
  source class, the resulting circuit-size upper bound is
  2^{k ell/(k+1)} (plus fixed padding/constant conventions),
  not polynomial. To refute it by E-language hardness needs a
  correspondingly stronger exponent >k/(k+1) at infinitely many
  eligible lengths (after padding); ordinary conjectural
  E⊄P/poly alone does not imply that much. Such a failure would
  supply actual omission source behavior of the D2626 type,
  not automatically prove a first-order PV₁ endpoint.

This is why simply extending the compact proof to arbitrary formed
notation recursion is unlikely to be a safe unconditional plan.
The exact repeat class is still useful, and the new sparse-rational
counterexample is unconditional, independent of ordinary hardness.
The missing step is proof-specific restriction on the actual
Herbrand/KPT source, or a non-compact finite transcript construction
with a larger admissible circuit class. Do not confuse an arbitrary
oracle truth-table generator with a particular extracted PV proof
strategy.

## 4. Controls

Native Python tests evaluate the identical finite arithmetic recursion
with exact stage cap. Seven small N,k calibrations, all complete
address reference tables checked; 4,440 isolated scaled radix digits,
70 run-count comparisons, 4 explicit same-G padded actual native
reply cases (N32/N64,k1 and N8/N16,k2), 72 sampled physical rows.
Nine additional arbitrary repeated-block cases at N8/16/32,k2,
with completely exact address reference tables and 108 sampled
physical native rows from replies padded to exactly the same paid
G. Actual D2634 parent codec and evaluator are used, not a separate
abstract gate table. Total 180 physical samples. Some small initial
calibrations deliberately cannot fit G and are not counted as
same-budget witnesses. Nine standalone Lean checks of exact
radix arithmetic and bit-address/cap results passed, ordinary
axioms only, no sorryAx. Actual formed notation source status
recorded below. No push.

Final historical adapter PASS: NativeSpaced2666 imports the exact
archived BinaryPVIteration and verifies ten further principal
declarations: exact step and stage, actual spacedCode result,
literal three-marker proposal_exact and proposal_paid, actual
isolated scaled digit, exact repeat step and stage, repeatCode_exact
and repeatCode_address. All ordinary Lean axioms only, no sorryAx.
Total 19 clean printed audits across the two modules. The two
earlier wrapper attempts were corrected (explicit Fin cases in
actual composed argument evaluation); only final clean output is
sealed. The actual standard Code and word-level bit identities
are now checked end-to-end for this particular long-output
notation class. Global sparse-run asymptotic contradiction,
gate-cost estimate and E-language reduction remain mathematical
proofs using these and previously checked components.
