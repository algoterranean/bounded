# R3533 — Exact local time-failure complexity: an unconditional bounded-matrix barrier

## Main theorem (external, ordinary standard semantics)

The unchanged historical local predicate **NumericBad** from
C2569_C2576/L2573/NativeChecks2573.lean is

    Marked(F) AND NOT (
      NumericTerminal(+ ,e,F,d) AND NumericSat(F)
      OR NumericTerminal(- ,e,F,d) AND NOT NumericSat(F)).

NumericTerminal is the actual first-terminal and clipped-clock
existential, not a supplied computational oracle. The checked
numeric_terminal_exact, numeric_sat_exact, numericD_exact and
later all-model actual firstRecord completion give the intended
literal interpretation. In standard N, on legal e, d≥1 and legal
raw F, it means exactly that the original five-work native machine
does not give the correct signed first-terminal answer by its actual
time budget (|F_raw|+2)^d. Actual raw marker is removed when
running the machine, and the old standard clock exists iff the
actual elapsed time reaches that numeric budget condition. For
the supplied-Q variant the same standard statement is obtained
by quantifying over the actual signed record and the valuation
challenge, NOT by a nominal compressed machine simulation:
on satisfiable F and a supplied genuine valuation w, YES plus
actual Val permits a record, NO does not. We only use legal
instances and a known satisfiable F in the hardness reductions.

**Binary-degree theorem.** The standard language of instances
(e,d,F) with actual NumericBad and d in binary is 2-EXPTIME-complete
under FP many-one reductions. Hardness already holds (a) for a
fixed known-satisfiable F, variable e; (b) for one fixed e*,
varying syntactically tautological F_x; and (c) in either
construction with e a standard globally total, semantically
correct SAT decider, and failure caused solely by a *late YES*
on the test formula. Here (c) is promise-hardness: global
correctness is not asserted polynomial-time recognizable.

**Intrinsic length-carrier theorem.** If input represents the
degree d by a physically supplied carrier u of length d (the old
intrinsic BinaryTDec length-sort convention), the corresponding
standard local failure language is EXP-complete under FP many-one
reductions. The fixed-e* and pure-timeout strengthening hold as
well, and e* can have a global exponential time upper bound.

Consequently there is **unconditionally no one fixed bounded
LPV formula** standard-equivalent to NumericBad for binary
numeric d, even if specialized to the single fixed e*. A fixed
bounded LPV formula defines a problem in PH, whereas
PH⊆EXP⊊2EXP by standard time hierarchy. This does not merely
require time to produce huge *supplied* words: it is the
complexity of their semantic nonexistence, without supplying
them. For the original length carrier there is no equivalent
open/FP predicate unconditionally (P⊊EXP); a general bounded
formula would imply PH=EXP, which is a major open collapse,
not an established impossibility. No object-proof equivalence
between binary-d and length-carrier presentations is claimed.
These results concern fixed formulas uniform on all inputs,
not different formulas for each exterior fixed degree.

## 1. Exact upper bounds

Let total physical binary input length L include the dense
native code, formula, and degree. Native syntax, raw valuation
and gate/rank/header checks are ordinary polynomial-time in
their actual explicitly supplied inputs. For legal source
e, deterministic simulation for T native steps can be done
in poly(T+L) ordinary time using literal table lookup, and
first-terminal sign is unique. An existing standard terminal
trace can be physically serialized, but when *deciding* the
predicate from just e,d,F it is enough to simulate through
T=(n+2)^d, n=|F_raw|. Determine actual SAT(F) by exhaustive
valuation of at most n names, in 2^{poly(L)} time (raw unary
name coding included, no compressed witness chosen). Then
compare the actual timely sign with SAT truth. Marked but
malformed raw formulas can be handled by the exact raw verifier
rejecting every assignment; malformed code/invalid degree
handled by the literal guards. The standard equivalence to the
old full physical receipt uses the exact standard firstRecord
and clock semantics, not a claim that full records are FP in
the unsupplied input.

Binary case d<2^L, so

    T ≤ (L+2)^(2^L) = 2^(2^L log₂(L+2))
      ≤ 2^(2^{O(L)}).

Polynomial simulation overhead retains 2-EXP. Carrier case d≤L,
so T≤(L+2)^L=2^{O(L log L)}, in EXP. Even generating actual
rectangular history and clipped clock (if needed) costs only
polynomial in T+d+L, thus does not increase the stated classes.
The upper bound is on the local predicate; no assertion about
uniform total correctness of e over all formulas is made.

## 2. Concrete native specialization and fixed SAT formula

Let K be any language in 2-EXP; choose a fixed ordinary total
deterministic deciding machine M with T_M(x)≤2^{2^{p(|x|)}}
for a fixed polynomial p after increasing it by constants.
Choose the standard single-work-tape, three-symbol machine
convention (0/1/blank as native trits 1/2/0, semi-infinite
left boundary); the ordinary fixed-tape alphabet simulation
incurs only fixed polynomial overhead, absorbed into p.
Embed this fixed machine as a native body on tape0; native
input tape and other four work tapes are ignored. Each
source transition acts by the corresponding physical trit
row on tape0, with other head moves stationary and unchanged
data. A fixed source alphabet or left marker can be encoded
by a fixed-width binary block, decoded by finite control.
This is the conventional standard machine compiler, not a
claim of its correctness in arbitrary PA models.

Here is the literal hardwiring construction, also checked in the
finite native controls. For word x of length m, introduce m fresh
loader states writing trit 1+x_i to successive tape0 cells and
advancing right. Then m fixed rewind states move the tape0 head
left to origin (the exact m moves are known from the generated
states); cell m is blank as end delimiter. Relocate the fixed
body's live states by 2m; its YES/NO destination codes shift
by 2m too. For q_body live body states the combined table has
q=2m+q_body. Each fresh state has all 4*3^5=972 actual native
rows (not a compressed row generator in the physical code),
each encoding one destination of width (q+1).bit_length()
and eleven 2-bit actions. The physical code is q unary header
bits, delimiter, all 972q rows, and final mark. Its length is

    q+2 + 972 q ((q+1).bit_length()+22)
       = O((m+q_body) log(m+q_body+2)).

Assembly is ordinary FP in |x|, no execution of M needed.
Physical time is 2m plus the body's runtime. One can similarly
hardwire a second binary parameter d or a fixed input comparison
routine with a polynomially larger prefix. The finite actual
implementation follows archived C1201/native_wrapper1130.py
serialize/parse/scan_index, and the real firstRecord
packing/check in C2001_C2008/G2004/packed_q.py. No generic
machine or counter is run in the Python verifier.

Take F₀ a fixed marked satisfiable unit formula and fixed
genuine satisfying assignment w₀. Let e_x ignore F for now,
load x, simulate M, and terminate YES iff x∈K, NO otherwise.
Set d=2^{p'(m)} where p' is the fixed increased polynomial
accounting for all real tape overheads and the prefix.
Its BINARY representation has exactly p'(m)+1 bits and is
constructible in polynomial time. We never allocate a trace
of length d or compute the astronomical power in the reduction.
Actual standard elapsed t_x ≤2^{2^{p'(m)}}=2^d≤(n₀+2)^d,
n₀=|F₀_raw|. Consequently the actual corresponding terminal
receipt and clipped clock EXIST as finite ordinary words.
Sign is correct iff x∈K since F₀ is known SAT. Thus

    x∈K  iff  (e_x,d,F₀) is NOT NumericBad.

Using K's complement (2EXP closed complement) gives
hardness of NumericBad itself. For the supplied-Q version
use w₀ as actual valid challenge; a timely NO cannot satisfy
the genuine Q record. For unary carrier and EXP use target
runtime ≤2^{p'(m)}, take numeric d=p'(m) and generate a carrier
of exactly d bits. The same argument gives EXP-hardness.

## 3. Fixed native e* with tautological data formulas

To instantiate one single complete language explicitly, take
K_j = {<M,x,1^r>: M accepts x within exp_j(r) steps}, j=1,2,
where exp_1(r)=2^r and exp_2(r)=2^(2^r). These are EXP/2EXP
complete by universal simulation (fixed polynomial overhead),
and the reduction from any language of the class supplies
its fixed M and r=p(|x|) in unary. Thus one fixed decider
of K_j can be chosen independently of all reduction inputs.
This also holds with a single FIXED hard-compilation target
machine e*: use the literal input tags

    clause_i = (v₀ OR ¬v₀ OR l_i),
    l_i = v₀ if x_i=1, else ¬v₀.

The ordered list of these clauses is F_x. Every F_x is
tautological and in particular SAT with the same simple
one-bit valuation for nonempty x (empty conjunction has its
actual width-zero valuation). In the actual
raw CNF token representation, a clause opens with 000,
contains three sign/one-stroke/end tokens, and closes with
001; each clause therefore occupies exactly 33 raw bits.
Tags differ in the third literal's sign bit. Their syntax
retains duplicate literal occurrences and the ordered clause
list. Hence F_x can be generated and parsed in linear time
and has n=33m raw bits, plus the outer highest mark.
This is not an arbitrary encoding or a compressed input.

A fixed native e* recognizes these tagged words, decodes x
onto its work tape and executes fixed M; it takes fixed
polynomial overhead in input length and runtime. Take
d=2^{p'(m)} (binary) / d=p'(m) (carrier) as before. The
cap dominates real execution. Thus Bad for this *fixed*
e* and variable d,F_x is already hard. Fixing the
machine in the supposed bounded formula cannot remove
the impossibility in the binary-degree setting. The native
finite controls below construct one actual fixed native
tag-testing parity machine, not a generic 2EXP-complete
decider implementation.

## 4. Pure timeout strengthening, even for total SAT-correct machines

The above may seem to exploit wrong terminal signs instead of
time. It is possible to remove that entirely.

For fixed F₀ and hardwired x,d, construct e_{x,d} which
first checks if its actual raw input equals F₀. On other
inputs execute ordinary exhaustive SAT, terminating with
the correct sign. On F₀ run the chosen fixed M(x). If
M accepts, halt YES promptly (within the same paid bound,
by increasing p' for the decoder and setup overhead).
If M rejects, run a finite deterministic delay of at least
(n₀+2)^d+1 transitions, then halt YES. Such a delay uses
a fixed finite native program with stored binary d and n₀:
allocate d base-B counter cells, B=n₀+2 fixed, then traverse
all B^d counter values by ordinary odometer updates. Each
increment or enumerated value consumes at least one native
transition, add at least one final transition; a base-B
digit is a constant-width binary block. Allocation and
all delayed computation are standardly finite and eventually
terminate, but cannot finish within the original cap.
The dense code still has length polynomial in m+|d|;
the astronomical counter is allocated DURING execution,
not during the reduction or encoded as advice.

Thus for each output code, both timely and late branches
are actually correct as ordinary SAT decisions, always YES
on F₀; all other raw inputs have the exhaustive correct
fallback. The reduction proves hardness even on the promise
of globally total, correct e. It requires no proof that
some given unknown input code satisfies that promise.

For the fixed tag machine e* similarly recognize F_x,
compute the same D(m)=2^{p'(m)} (or p'(m) for carrier) from
m inside its own program; on accept return prompt YES, on
reject delay beyond the precise (33m+2)^D(m), then YES.
Base B=33m+2 now variable, use d binary-encoded digits each
of width ceil(log₂ B), iterate the radix-B counter with
ordinary uniform arithmetic; at least B^d operations by
construction, all eventually finite. On non-tag formulas
use ordinary exhaustive SAT fallback. The decoder and prompt
branch runtime bound absorb the fixed extra D(m) computation,
which only produces the binary value d, not a unary copy.
This is a SINGLE fixed total and globally correct SAT
machine. Choose degree input according to the same explicit
D(m). Hence pure-timeout Bad in the tagged family is still
2EXP-hard or EXP-hard respectively. In the unary EXP case
e* has a global time upper 2^{poly(n)} even on its delay
branch, since d=p'(m), B=O(n), log₂ B=O(log n), and each
counter update is polynomial in d+log B; the other branch
and other raw inputs also run within exponential bounds.
This shows that an exponential global upper alone does
not force a bounded local matrix representation (unless
PH=EXP). The actual full native generic delay/compiler
argument is external standard machine theory. No arbitrary
PA-model correctness or runtime theorem for it is claimed.

## 5. Relevance to conventional negative D and fixed O

The usual Parikh/FP witness extraction strategy for a
hypothetical classical proof of forall e,d exists F Bad(e,d,F)
would require a bounded matrix or some proof-dependent
bounded witnessing interface. Our exact 2EXP complexity
result rules out the simple approach of replacing the
whole actual local matrix by a fixed bounded LPV formula
in the binary degree presentation, even on the standard
model and even for a fixed arbitrary (correct) solver.
The argument does NOT prove that no smaller sufficient
counterexample condition can be used in a given proof;
nor that an existential statement cannot have a bounded
standard equivalent under P≠NP (e.g. its standard truth
could be represented by a trivial sentence). It concerns
the pointwise literal local predicate, with individual
inputs and source retained. Classical Herbrand/KPT
extraction can access actual long receipts and does not
require a bounded equivalent of Bad; hence no classical
negative-D unproof or independence follows directly.

The ongoing fixed universal O approach avoids the uniform
arbitrary-source problem. Its exhaustive fallback suggests
a fixed standard exponential upper bound, so the 2EXP-hard
arbitrary e* does NOT imply comparable hardness for that
particular O. One possible genuine direct proof target is:
derive, from the exact O physical implementation, a bounded
LPV equivalent of its actual positive-only failure matrix
with binary numeric d, in the actual proof theory, and
complete the literal ordinary D↔O equivalence. Then a
hypothetical classical proof of forall d exists F,w
Bad_O(d,F,w), with the bounded matrix, would by Parikh
provide |F|,|w| ≤ poly(|d|) (for all binary d), while the
actual exponential fallback O succeeds on all satisfiable
inputs of that length within 2^{poly(log d)}≤2^d≤(n+2)^d
for large d, contradiction. The relevant theory must have
Parikh bounding of bounded matrices and a genuine proof
of the equivalence (standard agreement with some PH
predicate is insufficient). This is a concrete next target,
not a proved new lower-bound nonproof. Knowledge that O
has an exponential upper alone cannot justify the bounded
matrix: section 4 gives an EXP-hard fixed SAT machine with
exponential upper. No hardness or PH membership claimed
for the *particular actual O*.

Contrast R3517/R3525: those yield conditional a.e. NP
circuit-lower consistency from uniform factoring hardness,
and ambient-circuit elementarity/pair refutation. They
attack positive circuit uniform correctness, not negative
D proof sources. The current barrier is unconditional and
about local matrix complexity, not their factoring premise.
Primary related literature:
Chen–Jin–Santhanam–Williams, *Constructive Separations and
Their Consequences*, TheoretiCS2024, arXiv:2203.14379,
https://arxiv.org/pdf/2203.14379 , Theorem5.5/Cor5.6
already gives deterministic constructive refuters for every
fixed polynomial-time algorithm attempting a paddable
NP-complete language under P≠NP; their refuters need not
be uniform in an internal binary degree. Their Theorem1.9
nonconstructively separable NP languages are explicitly not
NP-complete, so cannot directly transfer by an arbitrary
SAT reduction. Chen–Li–Oliveira LMCS2025 Theorem3.6
(https://lmcs.episciences.org/16491/pdf) arbitrary-matrix
intuitionistic witnessing and our prior R3437/R3445 already
give exhibited-counterexample nonproof in intuitionistic
theories. We do not re-claim those or conflate literal
intuitionistic negation with a positive existential.

## 6. Kernel and actual native finite controls

ClockScale3533 checks concrete exponent pay inequalities and
the actual contiguous loader/rewind state accounting and
relocation of live and terminal destinations. It does NOT
mechanize the deterministic time hierarchy, full native
decider simulation, hardness classification, or arbitrary
first-order proof theory. Native controls materialize real
dense historical rows for a hardwired word loader plus
a fixed trit parity body, actual full native firstRecord
and clipped clock, signed Q on fixed SAT formula and
rejection of late clock records. Also a FIXED finite
tag-source on actual tautological formulas returns YES
on every test, with two extra physical input sweeps on one
parity causing only a deadline miss (not wrong decision).
This illustrates exact tag syntax and pure-timeout behavior;
the finite tag source does NOT implement the other-input
exhaustive fallback or generic 2EXP computation.

Final actual controls passed: 12 hardwired codes (3,376,884
dense code bits, 174 physical transitions, 72,198 trace bits,
954 physically encoded clock bits, 20 timely signed Q checks,
4 late clock rejects, 13 Bad cases); 48 sparse binary degree
parameter checks up to 4097 physical bits. Fixed tag source:
69 live native states, 1,945,043 dense code bits, seven actual
tautological inputs, 812 physical YES-only steps, 2,521,326
trace bits, 4,109 actual clock bits, 11 timely checks and three
pure late-clock rejects. Both blocks use actual historical
first-record packing, independent checker and raw Val. These are
not enormous-time experiments. Lean 4.26.0 eight clean prints,
one axiom-free, no sorryAx; harmless unused-q linter warning.
