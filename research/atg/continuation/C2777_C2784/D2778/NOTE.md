# D2778 — one fixed Levin solver in the polynomial unary-sequence hull

No BRCP or variants; no unguarded raw-F two-sided decision claim.
This is a fixed-machine strengthening / alternate proof of the old
variable-degree search and certified-verdict formulations, not a new
broad standard-equivalence independence theorem.

## 1. Fixed actual machine

Use the historical native two-work-tape search model, genuine
RawParser.verify, read-only raw F and unread append-only output.
Fix a universal binary-program interpreter and one standard legal
native E independent of any proof or degree. Stage K enumerates every
binary program of length ell<=K, simulates each on F for 2^(K-ell)
steps, checks outputs by actual Val, and accepts on the first verifying
assignment (emitting its unmarked bits and entering native accept).
A positive F eventually succeeds because a finite witness can
be printed by a program. Ordinary polynomial-overhead simulation
and actual verification give, for a length-ell program producing
a valid answer on the same F in t steps, one fixed c bound

    tau_E(F) <= (|F|+2)^c (2^ell(t+1)+2)^c.

Indeed each stratum has exactly 2^K simulated steps, and all
strata/stages and physical simulation/check costs have fixed polynomial
overhead in |F|+2^K+2. No degree input is given to E. One may also
recognize sound complete ordinary EF refutations or counted
exhaustive falsity tables in the same schedule and reject on them:
then E is standardly total without altering correctness of its
positive branch. This does not establish represented NO termination.

## 2. Direct finite proof-source elimination

For this fixed E let S_E be the actual open supplied-checker sentence

    forall u exists F,a forall t,W,Z:
        Val(F,a) && !GoodSearch(E,F,u,t,W,Z)

where GoodSearch means actual first positive terminal, verifying
emitted assignment and historical capped-clock check at elapsed t
within (|F|+2)^(|u|+1). Use actual marked encodings and FP tuple
projection as D624. F,a precede all counterreply fields. Assume
a proof from a sound universal FP theory. Finite Herbrand
extraction (D624) gives a finite disjunction valid for arbitrary
total counterreply functions. Flatten all applications in
proper-subterm dependency order; choose u canonical length d.
Compute F_i,a_i using earlier replies. If invalid reply fixed
dummy. If valid, simulate E until accepted, record actual trace
at elapsed tau_i, and compute capped W; for small d where
tau_i exceeds the full ordinary bound it can be invalid clock
data (or D624's true saturated prefix), but this costs polynomial
in the recorded elapsed time, not full power.

For each stage i there is a program p_i containing all fixed
source terms through i, the fixed E code, and self-delimiting
binary d of O(log(d+2)) bits. It builds canonical u, reconstructs
earlier replies by running E on earlier valid candidates until
acceptance and building their actual records, computes current
F_i,a_i and outputs a_i. It may ignore supplied input since
it is executed on exactly F_i. No circular runtime assumption:
p_i reconstructs only stages j<i already shown to have actual
polynomial costs; repeated keys get deterministic same replies.
By finite induction p_i runs in poly(d), has length O(log d),
and F_i,a_i have polynomial lengths. The fixed Levin bound
then gives actual elapsed tau_i poly(d), and physical capped
trace/reply costs remain poly(d). The fixed exponents may
depend on the finite proof but not on d. For sufficiently
large d every real tau_i<=2^d<=(|F_i|+2)^d. All Good cases have
actual successful capped-clock replies; invalid cases fail Val.
Thus every disjunct fails on the consistent deterministic
counterreply table, which extends arbitrarily to unqueried
pairs. Contradiction. Unlike D624, the machine E is fixed
before the proof. Its variable-machine broad nonproof was
already established in Cycle626.

## 3. Explicit positive submodel, no proof-sensitive machine selection

Fix a nonprincipal ultrafilter D on positive natural d.
In the standard FP-language ultrapower take the induced substructure

    H = { [f(1^d)]_D : f a fixed ordinary unary-input FP function }.

Standard constants are represented; closure under every fixed
FP function follows by composition, so H models all true
universal-open FP axioms U, hence universal PV. It contains
canonical degree marker u=[1^d]_D (using exact marked convention).
No initial-cut or PA induction claim.

Take ANY F,a in H satisfying actual open Val. Choose their fixed
FP generators f,g. Val(f(1^d),g(1^d)) holds on a D-large set by
quantifier-free truth and Los. A fixed ordinary program with
binary d literal of O(log d) bits writes 1^d and computes g(1^d);
its runtime and F's length are polynomial(d). Levin gives
E's authentic accepting halt in polynomial(d) on that set.
Construct total FP generators for the counterreply: compute
f,g and check Val; if invalid output dummy, otherwise simulate E
with a fixed polynomial timeout chosen to dominate the bound,
record the actual terminal and full short history, and construct
the actual capped W. The timeout is only a bound for the
external generator's FP status, not a field/premise of target.
For sufficiently large d, tau<=2^d<=(n+2)^d. All returned fields
are actual FP sequences hence in H; Los and quantifier-free
absoluteness yield accepted actual checks in H. Consequently

    H |= exists u forall F,a
         (Val(F,a) -> exists t,W,Z GoodSearch(E,F,u,t,W,Z)).

Therefore U does not prove S_E. If P!=NP, no fixed standard E
and ordinary d can solve every positive F at that bound
(otherwise externally time out and verify to decide SAT in P),
so S_E is standard true and U cannot prove its negation.
Same for bare universal PV with exact open supplied-checker
sentence. Since S_E is a fixed instance of the universally
quantified-machine negative statement, nonproof also transfers
to the latter, already known from D624/PI218.

Exactly the SAME H and degree marker work simultaneously for
every fixed standard FP verifier R, with its own fixed Levin
search E_R: each R and pair of generators has a fixed polynomial
bound and finite exceptions are ultrafilter-small. This is an
external countable family with fixed standard verifier and
machine, not internal quantification over nonstandard verifier
codes. No PA, arbitrary strong theory or finite-model claim.

## 4. Fixed total decision A and exact gap

For old D632 certified-verdict decision, fix a standard total
native five-tape A using the same Levin schedule for actual signed
certificates (actual Val witness for YES, ordinary EF proof under
the original complete sound checker or D632's counted exhaustive
table for NO). Every accepted candidate Y=(F,b,C) has a genuine
unique correct sign. For Y in H passing its fixed checker, the
binary-d program reconstructs the certificate C by computing the
fixed generator for Y. Thus A's actual elapsed time is poly(d)
and all actual short histories/clocks are generated in H. This
gives a single H and fixed A satisfying the positive certified-
verdict counterpart on BOTH signs. The finite Herbrand proof
also transfers by having p_i reconstruct Y_i then emit its signed
certificate from the computed candidate, never an extra external
input. No assumptions about efficient generation of certificates
from arbitrary F: their membership in H supplies the generator.

Precisely why this is NOT conventional raw-F two-sided decision:
an internally negative F can lack any represented refutation or
other effective sound negative certificate in H. A can halt on each
ordinary negative coordinate yet have superpolynomial(d) elapsed
time there, leaving no represented terminal/history. Standard
machine totality does not repair this. P!=NP alone remains open
for the original unguarded raw-F two-sided decision formulation.
No new additional premise for that theorem.

## 5. Exact checked scope

Native2778.lean imports original PaperI and PaperIRawSearchVerify.
Given actual parseMarked and checkRows of the historical two-tape
search run, a final accepting state and actual RawParser.verify of
its emitted output, and 1<=tau<=2^d, it constructs actual packTrace
of those very rows and a checkPackedClock certificate. The history
length is <=21*(|E|+|mark F|+tau+4)^2; clock length exactly
(d+1)*(tau+1)+1. This is a genuine historical serializer, not
a new hypothetical encoding. The lemma starts from a successful
actual run; it does not implement the universal Levin machine.
Its compiler/time bound is the external standard TM simulation
argument above. Finite2778.lean checks fixed finite DAG polynomial
growth, logarithmic advice-program arithmetic (constant-multiple
description overhead absorbed in the exponent), short cap budget,
and matrix polarity. All six new printed endpoints passed (1
axiom-free; only ordinary allowed axioms otherwise, no sorryAx).

Prior D624 and independently red-teamed Cycle626:
research/atg/results/D/cycle624.md and
research/atg/CAPPED_FULL_SEPARATION_626.md.
Certified-verdict D632 §7:
research/atg/results/D/cycle632.md.
[Sazonov MFCS 1980](https://cgi.csc.liv.ac.uk/~sazonov/papers/MFCS80.pdf)
and pinned [Schlesinger SazonovSAT](https://github.com/cslib-community/cslib-frontier/blob/438c4c954309b3a7af8405253ddf7dda0152a58f/CslibFrontier/Logics/BoundedArithmetic/SazonovSAT.lean)
already establish broadly similar verified-search consistency and
standard equivalence (prior Z757 review). Polynomial sequence hulls
also established methodology, e.g. [Bydzovsky–Muller](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim-lehrstuhl/muller/Bydzovsky_Mueller_2020.pdf).
No novelty claim before comparison of exact fixed machine and
simultaneous fixed-verifier strengthening. Original Oliveira 5.3
asks opposite polarity for each fixed named FP SAT search function,
not this internally variable exponent. No push.
