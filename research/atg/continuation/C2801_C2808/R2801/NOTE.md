# R2801 — direct native proof-source theorem with free exact reply lengths

No BRCP/coverage, paid markers, altered target or hull. This
extends ROOT2799's actual finite source challenge theorem:
prior complete binary record lengths need not count against
the short decoder-information budget. It rules out an explicit
source normal form; not a normalization of arbitrary PV proofs
or ordinary unrestricted independence.

## 1. Source class and result

Use the same literal ordinary raw-F decision lower statement
and quantifiers as ROOT2799:

    D = ∃e,u ∀F,w ∃z Q(e,u,F,w,z).

Here receiver is actual native first terminal history, true
capped clock at degree d=|u| (or d+1), and verified assignment
for YES, submitted witness fails Val for NO. This is not
ambient UNSAT certification. Consider fixed finite flattened
Herbrand/KPT source rounds A_j. Extend ROOT2799 by allowing each
decoder A_j access to **the full exact binary integer lengths
of all previous actual reply fields** in addition to literal e,
unary d and some arbitrary binary summary s_j of length ≤h(d).
These lengths can be large numerical values encoded in binary;
the decoder does not receive entire unary fields for free.
The actual candidate raw formula and submitted challenge are
both predicted by this total FP decoder. Summary s_j may depend
on every bit in earlier replies; no efficient summary computation
required. Prior signs can be supplied separately (constant
number of bits). The decoder premise holds for all actual e
under consideration and all passing-prefix dialogues, including
the literal specialized code below. We require the usual original
fixed packet framing: each field's physical length on the
chosen canonical packet determined by e, raw F, t,d, sign
and actual witness length. This holds for the historical
fixed-width rows, capped rectangle, unary time and degree, and
the exact PCM cert encoding proved below. For any other outer
framing the literal corresponding size law is required.

**Theorem.** No source in this class is universally winning,
if h is computable in poly(d) and h(d)=o(d). For each fixed
decoder collection/compiler, sufficiently small constant
h(d)≤gamma*d also works. In particular a proof using full
prior numeric lengths and only finitely many bits of other
record data via these decoders is defeated; exact binary
lengths need not themselves be guessed. This is genuinely
larger than a decoder allowed only other short summaries,
because physical length fields can encode O(L) arbitrary
binary digits when actual runtime is exponential in L.

## 2. Actual exact-duration native wrapper

Given literal legal two-work-tape source E with unread append
output, which is used only for its final decision sign, define
a real historical five-work-tape decision machine W(E,L)
with counter on third work tape and original raw input. It
ignores unread source append operations (source never reads them).
Both source work tapes and heads and input initially untouched.
L≥1 is a fixed external integer determining this wrapper's
finite-control shape.

- Initialize L ternary-1 zero bits on counter tape, advancing
  after each, then rewind L times. Exactly 2L physical updates.
- A tick first performs ONE actual source update (read input
  and two real work tapes; preserve actual moves/writes).
  If source already terminal, retain sign and freeze input
  and source tapes. Counter head at cell 0.
- Increment the L-bit little-endian counter: in exactly L
  updates visit all L cells with carry initial 1; store zero
  as ternary 1, one as ternary 2, move right each update,
  retain carry even if zero. Then rewind L updates to cell 0,
  preserving carry. No branch changes the schedule.
- At the last rewind, if carry overflowed enter actual outer
  YES iff source already at YES; otherwise outer NO. If no
  overflow, continue next tick.

Thus exactly 2^L ticks precede outer terminal, and for EVERY
raw input its exact elapsed time is

    T(L) = 2L + (2L+1) 2^L.

The source receives precisely the first 2^L updates it would
have had in its genuine separate run, freezing after its first
halt; outer sign is its completed sign (NO if source unfinished).
No fake idle rows after actual terminal: outer remains live
until fixed final rewind and genuine sign transition. Literal
row construction uses O(L(q+2)) states indexed by phase,
source state, carry and position; all 972 scan rows per state
are explicitly initialized, terminal labels relocated legally.
Dense table size polynomial in L and source code size, generation
FP in literal source, unary L. This exact wrapper is implemented
in fixedclock.py against the historical native parser, serializer,
and physical five-tape interpreter. 45 actual controls for L=1,2,3
and three real tiny sources with different input-dependent
halting times/signs passed: exact T, sign, original input head,
both work tape contents/heads, and counter reset. No host
counter execution during native run. Toy sources only; not a
full Levin/source-decoder implementation. The counter arithmetic
and exact fixed schedule are also checked in Lean.

## 3. Reconstruct lengths without circular guessing

Fix the finite decoder source of §1. Choose a sufficiently large
fixed integer J and at each large standard d put

    L(d)= J*(h(d)+ceil(log2(d+2))+1).

The binary T(L) is computable in poly(d): its bitlength
O(L+log L) is polynomial d. Use literal self-specialization
as prior D624/ROOT2799. The two-work-tape source p takes
its own literal template bytes and d, reconstructs its own
source table and exact outer W(E,L(d)) table with the fixed
generic compiler, computes L,T and knows actual e_d. This is
the ordinary staged code construction external to PV (not
an asserted efficient internal recursion theorem). A fixed
template receiving its bytes and d avoids infinite self-code
text. Its code size and reconstruction time polynomial(d);
the actual wrapper size O(Lq) is likewise polynomial(d).

Enumerate all possible vectors of summaries s_1,...,s_j
(up to h bits each) plus prior terminal-sign bits. For each
path compute decoder candidates in chronological order.
When decoder A_i returns F_i,w_i, calculate actual field
lengths of canonical hypothetical reply using T(L), q of
e_d, d, raw F size, sign bit, and witness length: on YES
the historical marked assignment has exact raw maximum-name
width plus one marker; on NO choose fixed dummy. Malformed
guard branch has known canonical dummy/NO framing. No
specific satisfying assignment bits are required to compute
these lengths. Supply these exact binary integer lengths
to following decoder. The path may be inconsistent or
have impossible signs; it is deliberately still enumerated.
All decoders total. Historical full trace length is exactly

    (q+2)*width(q) + (T+1)*(q+2+(n+2)+15*(T+1)) + 1

for decision (n=raw F length). Capped clock row framing and
exact encodeCert size likewise computed by fixed integer
expression; our Lean actual canonical_size_exact proves
their exact identity for actual RowsSem chronology. No giant
packet bytes are generated internally during this length
calculation. For current fixed finite r, all candidate and
challenge widths poly(d): decoders receive poly(d) literal
code, unary d, short summaries and O(L+log L+log n) bit
encoded lengths; induction through r fixed paths bounds
candidate widths polynomial(d). There are 2^{O(rh+r)}
summary/sign vectors. Each evaluated path costs polynomial
d (including true raw validation and literal comparison to
actual input F of polynomial size). Accumulate YES if any
listed pair matching actual raw F has verifying submitted
witness; otherwise NO. No early-halt requirement for
source. Its computation completes by poly(d)*2^{O(rh+r)}
on every reached input, absorbing external native compiler
polynomial overhead. Choose fixed J large enough that
2^L exceeds this cost eventually. Constants/exponents may
depend on the fixed decoder and compiler; L appears polynomially
in source length but J is fixed. Most importantly neither
source simulation count nor length guesses determine L or T:
their closed formulas were chosen before enumeration. This
removes the circular attempt to guess exact reply lengths,
which themselves grow with time spent scanning guesses.

## 4. Genuine successful dialogue

For sufficiently large d, log2(T(L)) = L+O(log L) ≤ d
because h=o(d) (or suitable small constant coefficient gamma),
thus T≤2^d≤(n+2)^d for EVERY raw formula, even shortest.
Externally run actual wrapped e_d and build the real first
terminal history through T, with literal capped clock; teacher
does not provide fake compressed history. On YES choose a
genuine same-F verifying witness from the enumerated list
and use canonical exact marked size; on NO choose dummy.
At each actual proof round the true previously returned
full byte lengths agree with those calculated on the path
of its actual summary vectors and signs, inductively. Hence
its actual submitted (F,w) is among those enumerated. If
machine says YES, a same-F genuine satisfying assignment
passes Q independently of submitted w. If NO, every listed
same-F submitted witness fails Val, including actual w,
so Q passes for this challenge. All guard cases handled
by original convention. The same actual sign is used for
repeat F; deterministic canonical record/answer can be
selected consistently on repeated full keys. Thus all
source rounds fail to witness ¬D, contradiction. No
ambient negative soundness or claim e_d solves arbitrary
SAT required: only genuine responses on this dialogue.

This is a direct proof-sensitive theorem with a literal
new fixed-duration wrapper, not a theorem that arbitrary
PV extraction has this decoder, nor a full conventional
nonproof under a recognized complexity assumption. It
clarifies one possible normalization target: exact time,
degree, and physical size metadata are harmless even when
their binary information budget exceeds o(d); the real
remaining challenge is dependence on arbitrary actual
history CONTENT. Merely bounding number of reachable
pairs without efficient explicit decoder still insufficient.
No assertion of new novelty until prior art check beyond
ROOT2799 and the established fixed-clock compilers.

## 5. Verification scope

ClockShape2801.lean: four fresh clean actual kernel prints
(no sorryAx; ordinary axioms only). Checks counter modulo
before exact wrap, repeated schedule elapsed sum, and exact
canonical historic encoded native decision record shape
with actual PaperIIPCMSizeSynthesis. Native Python wrapper
45 actual controls, external proof of phase invariant and
literal state complexity above; no Lean formalization of
all native wrapper transitions or the full self-specialized
decoder interpreter. The latter uses existing external
template/compiler argument, not implemented in controls.
No file push.
