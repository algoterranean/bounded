# Independent G3414 peer audit

All five sealed source/log hashes verified. Fresh pinned Lean 4.26
replay: five principal checks, four axiom-free, no sorryAx.
Native stdout byte-identical: 26 actual raw formulas, 204 Val checks,
9,669 raw bits, 11,860 parallel NP batch queries, 2,980 seed groups,
753 singleton groups, 8 coherent outputs, 21,844 halving charts,
167,480 entries, 5,461 PIND boundaries and 21,717 sharp universal
counterexamples.

## Mathematical scope

The exact nondeterministic-circuit PRG hypothesis was independently
verified in X3408 at Dermer–Shaltiel CCC26 Theorem 4
(https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.18/LIPIcs.CCC.2026.18.html#Theorem4):
all-large exponential ND circuit hardness for one E language gives
explicit logarithmic-seed s-bit PRG, additive two-sided 1/s,
poly(s) computation. The link to older Shaltiel–Umans Theorem4.4
is cited in G; that PDF was inaccessible to the web tool here, but
the already verified Dermer theorem plus G3406 isolation gives
the exact one-batch selector directly. Submit all hash-existence,
distinct-pair, and bit-existence tests for every candidate seed
before hearing answers, select a singleton by postprocessing, and
decode that one actual witness. No deterministic SAT solver or
arbitrary adaptive NP-oracle closure is asserted.

Buss primary *Proof Theory of Arithmetic*, §§1.3.3.1, 1.3.3.3,
1.3.4.1 independently checked
(https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf):
BASIC universal, S₂¹ = BASIC + Σ₁ᵇ-PIND, conservative Σ₁ᵇ-defined
functions. Thus G's U_par structural exact truth construction
is appropriate for the original LPV syntax: truth/dual of fixed
Σ₁ᵇ/Π₁ᵇ formula computable by a fixed ordinary NP batch; for the
nonsharp existential of Σ₁ᵇ and dual universal use ordinary NP
witness selector; sharp quantifiers over either class collect a
polynomial-size parallel table. These are genuine standard true
universal-open selector clauses proving exact bounded truth
equivalence in the extension, not merely equality on standard
inputs. PIND boundary uses all positions on the actual halving
chain, computed nonadaptively, not a numeric successor interval
of exponential cardinality or an assumed monotone truth function.
Universal true Σ₁ᵇ/Π₁ᵇ original-language clauses and original LPV
definitions then follow. No induction over arbitrary **new**
oracle-language formulas or conservative expansion is asserted.
This is a valid external first-order universal strengthening of
the original theory under the ordinary selection premise.

For an alleged proof of ¬D in that original theory, Herbrand
extraction in the stronger universal language yields finitely many
terms with parallel oracle functions, not necessarily FP.
EXP=NEXP supplies one fixed EXP decider for the compact universal
NE query language. A fixed FP^NP_parallel computation on inputs
deterministically generable in QP(d) can deterministically
regenerate each explicit query from compact index O(polylog d)
and unary log cap O(polylog d); call the fixed EXP decider,
for every query, then postprocess. Total QP(d) work. Term
composition is finite: each earlier deterministic output becomes
part of a later generator. No variable-depth adaptive NP closure
or long existentially selected histories assumed. The actual full
witness selecting program is evaluable by the same argument.
The finite-stage self-reference is the already checked G3390/3406
style exact standard-code compilation; earlier genuine replies
recomputed only through first-match stage, signs repeat coherently,
full physical actual packing and d×elapsed clipped clock QP(d).
Eventually elapsed ≤2^d≤(|F|+2)^d, without constructing the huge
power. Hence finite standard counterplay of actual Q gives the
claimed conditional nonproof of ¬D, provided the stated historical
literal LPV guarded transfer and external compiler are accepted.
This is not a newly kernel-certified actual all-model native
interpreter or proof translation.

P≠NP supplies standard falsity of D. The resulting two-sided
conditional statement for S₂¹ + true original-language universal
Σ₁ᵇ/Π₁ᵇ clauses is properly distinguished from G3406's PV case,
and EXP=NEXP is implied by E=NE via padding without asserted
strictness. The new named collapse remains entirely unproved,
not consensus, no compatibility with P≠NP established; no PA,
T₂¹, P≠NP-alone theorem. No scope blocker found.
