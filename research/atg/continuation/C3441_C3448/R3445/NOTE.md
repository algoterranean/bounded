# R3445 — exact literal SAT sign-exhibited nonproof, binary-degree extension to the intuitionistic hierarchy

This improves R3437's representation scope. It is a theorem about
the natural **exhibited** negative statement of the actual historical
conventional deterministic SAT decision formula in intuitionistic bounded
arithmetic, not an ordinary classical PV₁/S₂¹ independence theorem.
No BRCP, PaidEscape, ordinary unary hull, or public push.

## 1. Actual literal matrix and precise logical polarity

In `PaperIOrdinaryVerifier.lean` the old OrdinaryTDecFormula has
an exact semantic theorem OrdinaryTDecFormula_sem for any old V⁰ model:
    D_lit := ∃E,d [Legal(E,d) ∧ ∀F (Marked(F) →
               ((CT_+(E,F,d)∧Sat(F)) ∨
                (CT_-(E,F,d)∧¬Sat(F))))].
Here Legal is d≥1 and actual ValidDecCodeI. Sat is ordinaryRawSatFull
(actual raw verifier including the genuine empty-conjunction case).
CT_v is `PaperIActualDecisionSyntax.clockedTerminalFull v`:
∃ actual natural dimensions t,q,b,n and strings Z,W,
firstRecord_v(E,F,t,q,b,n,Z) ∧ clockFormula(n+2,t,d,W).
Use precisely these old definitions, with no NativeOuter2998 Q alias
and no submitted challenge w or separate Val payload in terminal.

The natural **sign-exhibited** negative of this literal statement is
    N_sign := ∀E,d ∃F,b [Legal(E,d) → Marked(F) ∧
       ((b=1 ∧ Sat(F) ∧ ¬CT_+(E,F,d)) ∨
        (b=0 ∧ ¬Sat(F) ∧ ¬CT_-(E,F,d)))].
Here b is a numeric Boolean (the corresponding Boolean variable
is explicitly constrained in the disjuncts); F and sign both
provided outside the matrix. This says that for each legal solver
and positive degree, there is an input with a specified true
SAT/UNSAT polarity for which the solver does not supply a correct,
timely first-terminal computation of that polarity. The sign is
not an annotation allowing the solver to cheat; rather the
counterexample finder exhibits which correct terminal is missing.
Classically it is exactly ¬D_lit: if D_lit fails at a legal E,d,
there is a marked input failing the signed disjunction, and
classical Sat/¬Sat selects missing correct terminal. Invalid E,d
can use a dummy F,b. Reverse direction intuitionistically follows
by eliminating the signed disjunction and contradiction.

The external proof uses the literal actual OrdinaryTDecI and
existing OrdinaryTDecFormula_sem on the old models. The standalone
SignedLogic3445.lean is a checked schematic logical equivalence;
the direct imported instantiation replay was pending and is excluded. This is an exact statement equivalence
in standard/classical semantics. **It is not an equivalence inside
intuitionistic proof theory.** In particular N_sign implies ¬D_lit
intuitionistically, but a proof of ¬D_lit need not exhibit F,b.
Full Gödel–Gentzen negative translation of a classical proof
does not preserve the outer positive ∃. We do not claim
IS₂¹⊬¬D_lit (its literal intuitionistic negative), nor classical
PV unprovability. Here independence means of the exact formula
N_sign and its own intuitionistic negation ¬N_sign.

The literal binary intrinsic presentation `BinaryTDec =
BinaryPVLiteralGrammar.closed OrdinaryTDecFormula` interprets
old numbers by lengths of carriers, while old words are numeric
bit encodings. By its checked BinaryTDec standard theorem, D_lit
means ordinary P=NP in the standard model; every standard integer
d is the length of a standard carrier and CT contains the actual
clock witness. For our external intuitionistic proof statement,
use the corresponding expressed literal formula in the ordinary
textbook intuitionistic first-order bounded-arithmetic language,
with the degree carrier u and literal d=|u|; not a claim of an
intrinsic Lean intuitionistic calculus (the archive proof
calculus for BinaryTDec is classical). All fixed syntax macros
can instead be expanded literally in that language. The marker,
lengths, number and string word bit conventions must match the
old definitions; standard satisfaction of these definitions is
what our one-round argument uses, not a new object-theory
equivalence between Q and CT.

## 2. Actual literal degree carrier: unconditional constructive nonproof

**Theorem.** In IS₂¹, even unconditionally N_sign above is
unprovable. Under standard P≠NP, N_sign is independent (it and
its own intuitionistic negation are both unprovable).
This is the sign-exhibited conventional literal negative statement,
not the literal `¬D_lit` in intuitionistic logic.

Use [Chen–Li–Oliveira 2025, Theorem3.6](https://arxiv.org/pdf/2404.11841)
(standard IS₂¹, arbitrary matrix following outer ∀∃). An IS₂¹
proof of N_sign would yield one fixed ordinary FP function
W(E,u) returning F,b with its full matrix true for every
standard input. It supplies both raw input and correct missing
terminal sign on legal E,d. Even if it happened to select a
false sign, the matrix would already be false; no computation
of actual SAT truth is needed by the counterplay.

Construct E_d by the exact standard source-template method
of ROOT3391/G3406/R3437: let G(p,d) be a fixed ordinary
polynomial-time literal native compiler/specializer that stores
p,d as explicit constants and executes p(label,d,F) with
label=p. Choose the single fixed p implementing:
1. compute literal E=G(label,d) using constructor G, not by
   executing the resulting machine;
2. form canonical u=1^d (actual carrier of length d), run W(E,u);
3. if raw input matches selected marked F (remove exact marker
   for native physical input), halt with selected sign b;
   otherwise harmless default NO.
The specialization E_d=G(p,d) reconstructs its very same
literal table, not an extensionally equivalent code. G accepts
arbitrary p as data and need not execute p to emit the table,
so there is no code-generation loop. Fix p,W,compiler once,
then choose large ordinary d. The dense table has size
poly(log(d+2)) if constants stored binary, or harmlessly
poly(d) for this first theorem; at selected F, W runtime,
raw length, physical simulation overhead are polynomial in d.
Actual elapsed T≤d^C≤2^d≤(|F_raw|+2)^d for sufficiently
large d. Construct actual finite firstRecord of the terminal
sign and clipped clock of length (d+1)(T+1)+1, using previous
G2004/A2998 historical physical builders. This externally
satisfies the *literal* CT_b standard interpretation, regardless
of any SAT witness. Contradicts ¬CT_b in W's matrix. Under
P≠NP, actual standard D_lit false, so standard N_sign true by
classical equivalence, and intuitionistic standard soundness
excludes proof of ¬N_sign. This result is simpler than R3437's
Q-specific sign derived from submitted Val: explicit sign is
provided by the natural missing-terminal witness itself.

This is an external proof with the prior standard native
compiler and actual literal record correctness; not a new
complete Lean implementation of arbitrary self-compiler or
intuitionistic witnessing. The proof applies also to any
intuitionistic semantically equivalent interior translation
with the same positive outer existential, in the precise
CLO §5 sense, not arbitrary proof-level interchangeability.

**Less annotated disjunctive negative.** One may omit b and
write ∀E,d∃F [Legal→Marked∧((Sat∧¬CT_+)∨(¬Sat∧¬CT_-))].
If the particular Legal guard is decidable in the intuitionistic
theory (e.g. ordinary FP equality in its natural explicit
representation), an intuitionistic proof gives a proof of
N_sign by case split Legal and then disjunction introduction
of b=1 or b=0. For the exact literal ValidDecCode this requires
an actual intuitionistic decidability proof, not mere classical
bit-check semantic equivalence. Alternatively, if the theory proves
uniform legality of the actual parameterized specializer G(p,d),
substitute G into the disjunctive statement before applying
outer witnessing. On parameters p,d, discharge Legal, choose
b by intuitionistic disjunction elimination, obtain W(p,d).
Then take p that computes W(label,d); specializing label=p is
the same self-reference. This alternative requires the uniform
literal legality interface in the named intuitionistic theory.
We do not claim that full interface has now been formally
verified. Neither argument extracts a missing positive
existential witness from literal intuitionistic ¬D_lit.

## 3. Binary numeric degree: unconditional hierarchy-wide exhibited nonproof

Define an explicit second ordinary LPV presentation preserving the
actual old *arithmetic number* d as the numeric integer variable d,
not the length of a carrier. Old number quantifiers range over
natural integers with their usual binary encoding; old string
values are ordinary marker-encoded finite words and their
literal length/bit operations interpreted by actual standard
FP predicates or conservative defining graphs. This is the
natural direct single-sorted numeric translation of the old
OrdinaryTDecFormula and N_sign, with the same actual CT
dimension variables, firstRecord and explicit clockFormula.
Call these D_bin and N_sign,bin. In standard arithmetic they
have exactly the same truth as the old statements and hence
P=NP and P≠NP respectively, with *no* change to the
clock bound or native machine. We distinguish the **binary
numeric degree** from the intrinsic archive's **length carrier
degree**. In particular the map d ↦ an actual word of length
d is not generally FP on binary d, and no proof-by-translation
from an unbounded intrinsic carrier to this presentation
or reverse is inferred.

[Samuel Buss, *The Polynomial Hierarchy and Intuitionistic Bounded
Arithmetic* (1986), primary manuscript](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/intuitionisticBA/intuitionisticBA_OCR.pdf),
§1 Theorem2, proved in §6 via Theorem1 and Proposition8:
for every exterior fixed i≥1, an arbitrary-matrix existential
theorem in IS₂^i is fulfilled by a function of level Δ_i^p
(i.e. FP^{Σ_{i-1}^P}). See the [author summary](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/intuitionisticBA/).
This is stronger than the classical witnessing theorem for
Σᵇ matrices, and specifically includes our arbitrary
clocked-terminal/no-proof matrix with positive outer existential.

**Theorem (external):** For every fixed i≥1,
IS₂^i does not prove N_sign,bin, unconditionally. Consequently
under standard P≠NP, N_sign,bin is independent of the full
intuitionistic hierarchy IS₂=∪_(i≥1) IS₂^i, including each
level. This is not the classical S₂/T₂ hierarchy; IS₂ denotes
this explicitly defined union of Buss's intuitionistic levels.
No EXP/NE/PH collapse or extra hardness premise.

Suppose a proof gives one fixed W in FP^{Σ_{i-1}^P},
whose input is actual E and **binary integer d**, returning
F,b. Use the same literal self-specializer G(p,d), now with
binary d static; code length poly(log(d+2)). The p template
reconstructs the exact E and deterministically simulates W(E,d)
including the whole fixed oracle query process. Each explicit
oracle query has length polynomial in |E|+|d|=polylog d,
and for each fixed PH level its ordinary oracle language
has deterministic exhaustive time 2^{poly(query length)}.
For example fixed-alternation polynomial witness formulas
can be evaluated by enumerating all alternating witness
assignments and their ordinary verifier; this is a deterministic
single-tape/multitape finite machine with finite fixed
overhead. The number of such queries is polynomial in
|E|+|d| and fully adaptive simulation stays
2^{polylog d}. Thus one fixed ordinary p and actual native
compiled table has elapsed bound 2^{(log₂(d+2))^C}
on W's own generated raw F, for some fixed exterior C
independent of d. Choose d sufficiently large so
(log₂(d+2))^C≤d, whence T≤2^d≤(|F_raw|+2)^d.
As before E_d halts at supplied b. The native program
does not need to create a unary degree or physically pay its
entire cap during the run. Independently construct the
actual clock witness as finite standard word of length
(d+1)(T+1)+1, and actual firstRecord. These existential
witnesses are not required to be generated by the solver,
nor fed back as subsequent W inputs in one round. We do
not assume they are polynomial in binary d's length;
this proof is external standard counterplay and the exact
historical clock check genuinely receives them. Hence CT_b
true, contrary to W's selected no-CT sign. Under P≠NP
standard soundness gives ¬N_sign,bin nonproof.

Extension from each fixed level to the union is by finite
proofs: a hypothetical proof from the union uses some
largest standard i. Its extracted oracle level and C
are fixed prior to taking d large. No unbounded alternation
interpreter is asserted. The same counterplay would defeat
a classical proof known independently to admit a single
fixed FP^PH witness of this exposed ∃, but classical KPT
extraction for this statement does not in general do so.

### Quantitative boundary and classical relevance

This extension is **representation-sensitive** for a
substantive reason: if W receives the literal intrinsic
degree carrier of d bits, its PH oracle queries may have
length d^c and brute-force oracle work 2^{d^C} cannot in
general be paid by 2^d. IS₂¹ needs no oracle and works
with the original carrier. Binary numeric d allows
polylog d input, but physically large old clock witness is
still present and retained. In later classical KPT rounds
those full receipt words can enter the next source and
make the above bound invalid. Even if clock can be replaced
by some LPV alias, genuine earlier physical native history
may grow superpolynomially in log d, and repeated raw
challenges with conflicting asserted signs prevent one
literal deterministic code from answering them both.
No arbitrary classical one-round normalization,
no intrinsic binary/unary proof-equivalence, and no
ordinary classical P≠NP nonproof claim made. The useful
classical proof-source constraint is precise: a single
fixed ordinary FP one-round literal sign witness (or
FP^PH in binary numeric presentation) is impossible.
This is not a generic restriction on actual multiround
PV proofs.

## 4. Prior and novelty calibration

Primary Chen–Li–Oliveira 2025 LMCS 21(3):26
[arXiv:2404.11841](https://arxiv.org/abs/2404.11841) gives
intuitionistic nonproof of fixed-polynomial co-nondeterministic
circuit bounds via arbitrary-matrix existential witnessing
and constructive refuters. Its circuit refuter problem is not
literal deterministic SAT machine invalidation. Buss 1986
supplies all-level witness theorem; Cook–Urquhart 1993,
[DOI](https://doi.org/10.1016/0168-0072(93)90044-e), already
show IS₂¹ cannot prove that EF is not polynomially bounded
(superpoly context); Buss 1990
[Kripke result](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ModelIS12/index.html)
strengthens that older EF result. R3437's HJLM-alone
fixed-degree IS₂¹ result instead uses the **provable
witness graph** in CLO Theorem3.6 plus ordinary classical
∀Σ₁ᵇ conservation; verified distinction from generic
external witness and KP89 superpoly result. It requires
HJLM's exact fixed k assumption and true Ψ_k for independence;
no HJLM-alone standard truth and no all-level lift of that
certification (higher oracle graphs need not be NP).
No prior primary source located stating the same
historical CT-sign formula and binary degree all-level
intuitionistic independence, but this is a short application
of classical recursion/standard simulation and established
Buss realizability, not a priority claim. Earlier R1316,
R1731 and R3437 one-round proof/intuitionistic reviews,
ROOT3391/G3406 external same-code compiler are direct
project precursors. Neither CLO's constructive result nor
ours is a classical unprovability theorem.

## 5. Mechanical verification

controls.py checks exact historical literal firstRecord and clipped clock
directly (without native Q witness conditions). A small one-query W
observes an actual stable unreachable transition encoding and binary
degree, evaluates a tiny explicit ∃∀ oracle problem deterministically,
then selects sign. The terminal sign specializes the same code with
metadata invariant, checked that W sees actual final code. This is a
restricted finite source and external standard record control, not
the general self-compiler or object witnessing theorem.
39 actual literal terminal cases, 14 YES/25 NO, 20 asserted truth
matches (the terminal only needs selected sign); 1,819,740 code bits,
4,383 trace bits, 12,447 physical clock bits and 39 opposite-sign
rejections. 128 sparse numerical binary-degree exponent checks;
no huge clock constructed for symbolic tests.

Final verification cutoff: corrected standalone SignedLogic3445.lean
passed 3 principal axiom audits (2 axiom-free, other ordinary propext,
Classical.choice, Quot.sound), no sorryAx. It checks the schematic
intuitionistically valid N_sign→¬D, classical converse and contradiction
given selected-sign terminal. The direct actual literal import replay
remained pending and is excluded (zero additional Lean checks).
External old literal matrix interpretation above uses the already
archived OrdinaryTDecFormula_sem. No full object intuitionistic
proof extraction or new actual import theorem claimed.
