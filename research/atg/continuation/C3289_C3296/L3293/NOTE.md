# L3293 — pure physical timeout reformulation and fixed-code proof-sensitive obstruction

The purpose is to exploit, not repeat, L3285's exact original
closed run/fault formula. We use actual cross-degree determinism L3277
and variable-clock monotonicity L2925. In every literal PA model:
a wrong native SAT verdict at any internal degree is a permanent
counterexample for that same input at ALL degrees. At greater degrees
the same wrong signed terminal persists, while at smaller degrees the
computation might timeout; it cannot return the correct opposite sign.
Thus ordinary failure from incorrect codes is separated from the
quantitative lower-bound problem.

Define globally sign-sound code: for every internal degree and every
nonzero input there is no wrong YES or wrong NO terminal. Define total:
every nonzero input has some internal degree with a signed terminal.
The exact negation of original PA_TDec is equivalent to the assertion
that every valid globally sign-sound total code has unbounded actual
physical timeout: for every internal degree d>=1 some nonzero input
has an actual full live history through (n+2)^d. One direction follows
from ordinary failure and correctness of any terminal. Conversely,
if a correct polynomial solver exists it is globally sign-sound by
cross-degree uniqueness, total, and never times out at its common
degree. The quantifier domain is exactly the original nonzero input
domain and arbitrary internal code/degree; no additional assumption
of standard totality is made.

This sharpens the ordinary failure disjunction into a fixed-code
proof-sensitive target. If one actual code is PA-provably globally
sign-sound and total but its pure unbounded timeout sentence is NOT
PA-provable, then ordinary P!=NP is not PA-provable (a proof would
transfer through the certified code). Under P!=NP the false positive
polarity is excluded by standard soundness, so such a criterion
would imply independence. Crucially, the criterion is only a target:
no such actual code or timeout nonproof has been established.

## Credibility / barrier

A simple exhaustive SAT decider is globally correct/total, but its
exponential runtime is readily bounded below, so it is not a plausible
candidate for the desired timeout nonproof. Nor does a universal
proof-enumerating SAT solver automatically close the gap. Marcus
Hutter, *The Fastest and Shortest Algorithm for All Well-Defined
Problems*, arXiv:cs/0206022 (primary author preprint),
https://arxiv.org/abs/cs/0206022, constructs a universal schedule
competitive with programs whose correctness and appropriate runtime
bounds have proofs. That result does not turn an arbitrary semantically
correct polynomial-time SAT solver into a PA-certified one. Its
proof-based universal correctness raises consistency/reflection issues
(the author's discussion explicitly notes formal correctness of the
universal algorithm would imply consistency of the proof system).
No generic proof enumeration or optimality conjecture is assumed.
The genuine fixed-code target here therefore requires a specific
PA-certified code and a separate provability lower bound for its
runtime. It is not equivalent to assuming an arbitrary proof source
has polynomial witness extraction, and no automatic transfer from
cryptographic circuit lower bounds is asserted.

Earlier L2925 established clock monotonicity but not the actual
cross-degree physical verdict uniqueness now available. The logical
characterization itself is elementary once those genuine literal
native facts are available. This is proof-target sharpening, not a
novel general complexity separation.

CertifiedTimeout3293 verifies literal pure arithmetic formulas for
global sign-soundness, total terminal existence and unbounded timeout,
with a free arbitrary represented code. Their meaning is checked in
all literal PA models. The certified totality itself forces valid
native header/rank existence by the terminal at nonzero numeral 1.
The all-model implication from negated original PA_TDec and this
total/sound certificate to its actual pure physical timeout assertion
is verified. No additional validity axiom or cut is substituted.

FixedCodeProof3293 closes both certification and timeout templates with
a closed term naming the candidate native code. The implication
negated PA_TDec -> (fixed certified total/sound -> fixed timeout) is
checked in every literal PA model. HilbertComplete2805, explicitly the
external standard first-order completeness interface for this actual
Hilbert calculus, obtains the corresponding literal implication proof;
actual MP transfers the fixed certificate proof and a purported proof
of ordinary inequality to a timeout proof. Consequently timeout
nonderivability for one certified code suffices for ordinary negative
nonderivability. The same proof consequence holds for the normalized
actual internal proof predicate by HBL1/HBL2, including nonstandard
proof codes. The named completeness interface remains explicit;
nothing is asserted about the truth of a candidate timeout
nonderivability premise.

CompactTimeout3293 is proof-scale sharpening: if PA proves ordinary
inequality and the fixed code's certificate, every compact binary
numeral instance of that code's actual pure timeout formula has a
Hilbert proof with the SAME finite induction support, SAME constant
proof-tree step count and linear total formula-symbol weight in the
degree numeral's bit length. This uses the exact previous compact
specialization L2917, not an assumed polynomial-size witness extraction.
Therefore either a finite-support superlinear symbol-weight obstruction
or an unbounded step-count obstruction for these fixed-code timeout
instances suffices to exclude a proof of ordinary inequality. This
restricts the earlier two-parameter failure-instance proof target to
one fixed genuinely certified machine and only timeout instances, but
again it is a sufficient criterion; it is not established for a real
SAT solver. The known hard-arithmetic proof-to-witness generic transfer
barrier still applies.

## Reproduction
Lean 4.26.0, archived actual native sources and checked L-role objects
as in replay.sh. Execute:

    bash replay.sh Persistent3293 CertifiedTimeout3293 FixedCodeProof3293 CompactTimeout3293

Four modules, 22 principal Lean axiom outputs (3 axiom-free; all others
only ordinary classical Lean axioms). No compilation errors or sorryAx.
No new independence theorem or mainstream extra complexity premise.
