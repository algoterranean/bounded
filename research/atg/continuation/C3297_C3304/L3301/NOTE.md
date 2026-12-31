# L3301 — reserved exhaustive candidate: actual physical exponential floor

L3293 gives a sufficient unprovability target: one actual native code
certified by PA to be globally sign-sound and total on every nonzero
word, whose pure timeout lower bound is PA-unprovable. We assess the
concrete reserved historical PaperI.NativeSATCode.nativeWord rather than
a surrogate machine. The prior L3213 signed termination theorem covers
**legal raw CNF inputs**, not all malformed nonzero words. We do not
silently treat it as the unrestricted certificate.

## Actual native lower-bound theorem

AdvanceStrict3301 strengthens the existing exact readyAdvance3189
actual physical failed-assignment transition to show the next parser
entry row is strictly later than the old one. ReadyLower3301 enriches
the actual literal DFormula induction invariant: after k failed
assignments the represented parser origin is at least k as well as
satisfying the original upper time budget. FailedLower3301 proves
this invariant for arbitrary internal (including nonstandard) assignment
indices using actual PA induction and original parser/assignment/carry
frames. RejectLower3301 propagates the new lower bound to the final
overflow/reject row: if every one of the actual 2^n assignments fails,
the elapsed terminal index is at least 2^n. FirstRejectLower3301 crops
the original complete physical record at the first terminal row with
this new elapsed lower bound intact. No externally fixed exponent or
fixed standard iteration domain is used.

ExhaustiveLower3301 obtains a literal first reject record at time
t>=2^n for EVERY legal UNSAT marked input of raw bit width n in EVERY
literal PA model. It invokes actual RawVal bridge L3205, original
assignment census and original rejecting machine. Any competing
NumericTerminal at a clock T=(n+2)^d<2^n is excluded by actual
cross-horizon first-record uniqueness L3269, after matching genuine
header dimensions, actual length and actual power graph. ReservedPhysical3301
then gives an actual complete all-live physical timeout at that clock,
not merely absence of a chosen certificate.

LegalCert3301 proves the reserved code is total with a signed correct
terminal at some positive degree on each legal word, and has no
wrong terminal at ANY degree on that word. Uses actual L3213 and
cross-degree uniqueness L3277, not a standard-machine argument.
This remains legal-domain certification, not the full L3293
all-nonzero guard. To establish the latter still requires proving
actual malformed-input rejection and totality in arbitrary PA models.

## Explicit arithmetic family and what remains formally checked

Repeated empty clauses are a particularly simple candidate family:
the raw token sequence is (000,001)^m, followed by the marked word
high marker. Its input bit width is n=6m, and any positive m supplies
an unsatisfiable empty clause. Every even token opens a two-token
clause and every odd token closes it; these cover all token positions
by division by two, so the ordinary raw grammar is valid, and no
clause can hit a literal. Within PA the literal marked comprehension
constructs exactly the bit pattern i=6k+5 below n, with marker n.
The all-model grammar/empty-clause bridge and explicit arithmetic
comparison can be developed separately; do not read the checked
lower-bound theorem as already containing that family.

For internal d>=1 choose m=2^(4d+10), n=6m. Since n+2<=8m,
(n+2)^d<=2^((4d+13)d), and n>(4d+13)d by elementary induction in d.
Thus 2^n>(n+2)^d. These are ordinary PA-provable power identities
and elementary inequalities; the specific uniform calculation is not
kernel-checked in this role. Together with the repeated empty-clause
grammar it yields an explicit pure timeout witness at every degree
for this reserved code. In particular the exhaustive candidate has
a transparent runtime lower-bound argument; it is not a plausible
source of timeout NONPROOF just because its search is exponential.

## Proof-search alternative and exact prior-art limits

A fixed PA-sound and PA-complete Cook-Reckhow proof system for UNSAT,
combined with Val for SAT, permits an unclocked universal Levin search
for a signed certificate. The exhaustive fallback ensures termination
if certificate completeness is not used. The natural proof-search
algorithm without bypass is sound and complete externally, and a
verified fixed proof system/actual native interpreter could give an
all-model PA certificate. Its polynomial runtime would imply both
ordinary P=NP and polynomially bounded proof lengths in the chosen
UNSAT proof system, because an explicit accepted proof must be
produced within the time bound. Conversely an actually polynomial-time
SAT solver plus polynomially bounded fixed UNSAT proof system would
allow polynomial-time bounded witness/proof search using SAT
self-reducibility; a Levin schedule with a constant description
penalty can incorporate that search. This is a standard external
algorithmic observation, NOT a formalized native compiler in this
cycle. It does not show a proof of superpolynomial runtime entails a
proof of non-p-boundedness: runtime can also be lost in search, even
if short proofs exist. If the exhaustive fallback can return NO
without an explicit proof, even the implication from fast runtime
to short proof length need not hold. These quantifier directions
matter for trying to use proof-size conjectures as a source of
timeout UNPROVABILITY.

Universal enumeration of arbitrary PA correctness proofs also cannot
be silently certified sound in PA; it calls for reflection of PA
proofs. Hutter's proof-optimal programs (arXiv:cs/0206022,
https://arxiv.org/abs/cs/0206022; prior primary discussion L3293)
operate relative to provably correct and time-bounded programs.
Reflection is not automatic. None of the above turns a standard
complexity hardness conjecture into the needed timeout nonproof for
a genuinely PA-certified solver. We retain the concrete fixed-code
target rather than introduce a new certificate-totality variant.

## Native finite controls

controls.py is a finite independent transcription of the literal
historical actionRaw table with the table clamp. It executes 127 raw
words of width<=6 (125 malformed), matching the ordinary raw-token
grammar/SAT prediction. For m=1 and m=2 repeated empty clauses it finds
exactly 64 and 4096 failed assignment trials, with elapsed 1095 and
69651 respectively: the lower 2^n floor is satisfied. These serve as
finite consistency checks, not as all-PA-model proofs of a malformed
parser or an independent native code generator.

RepeatWord3301 additionally verifies the literal marked payload for
every internal m: the actual F has length 6m+1, marker at 6m, and
every earlier bit satisfies iff exists k with i=6k+5. This is an
actual marked numerical word produced by the original literal PA
comprehension theorem, not a standard external sequence or assumed
bit vector. The precise connection from that payload to all internal
alternating grammar tokens and the final explicit variable-degree
power-dominance choice remain unverified. The next useful completion
for the reserved exhaustive barrier is those two small arithmetic
bridges; full malformed input correctness is separate.

## Replay

Pinned Lean 4.26.0 and historical/checkpoint archives per replay.sh.
Execute:

    bash replay.sh AdvanceStrict3301 ReadyLower3301 FailedLower3301 RejectLower3301 FirstRejectLower3301 ExhaustiveLower3301 LegalCert3301 ReservedPhysical3301 RepeatWord3301
    python controls.py

Nine modules, 13 clean principal axiom outputs (0 axiom-free), no
sorryAx or errors; all ordinary Lean axioms. The finite controls
above passed; no unsupported all-input certification, bare PA D,
negated D, or independence claim.
