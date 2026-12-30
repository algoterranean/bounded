# D2762 — direct unguarded terminal separation under finite-orbit fast SAT

BRCP and all variants remain paused. The new focus is the genuine
unguarded Paper V total-decision statement D rather than the
LogLog-paid variant. A substantial overlap was found with our
older C1118/C1131 full-length-cut work (especially
`recovered/C1131_growth_cut_classification/C1131_GROWTH_CUT_CLASSIFICATION.md`),
which already obtains a broader variable-height fast-SAT upper
bound. The theorem below is **not a new broad model-existence
theorem**. It gives a direct Herbrand/source refutation for the
ordinary supplied-checker formulation, confirms the actual
historical clock layout without a paid input marker, and
explicitly contrasts the result with ROOT2759's paid variant.

## 1. Exact target and plausible-assumption boundary

Paper V's actual conventional positive statement has one
internally quantified machine (A), one positive internally
quantified degree d, and every marked input F; it requires an
actual first-terminal history (Z), actual elapsed time (	au),
and the **capped** supplied clock (W). The native code is a
deterministic five-work-tape machine and the literal marked raw
CNF parser is fixed. It returns genuine YES or NO, including
negative malformed inputs. Clock rows are
[
 v_0=1,quad v_{i+1}=min\{	au,(|F|+2)v_i\},quad
 v_d=	au .
]
The degree in binary presentation is a word-length variable
represented by an actual unary degree marker of length d.
The stored clock has exactly ((d+1)(\tau+1)+1) one-hot bits;
the trace is polynomial in actual elapsed (	au), input length,
and machine size (see Paper V and prior C1131 record-width
audit). It is not a trace padded to ((|F|+2)^d) steps.
There is no LogLog or other input-size payment guard.

**Sufficient hypothesis:** SAT admits a deterministic
quasipolynomial-time algorithm, and P≠NP. Standard
polynomial-overhead compilation to the actual native machine
preserves quasipolynomial time: first parse raw CNFs, reject
malformed, translate legal raw CNF to ordinary SAT, simulate
the chosen algorithm on finite tapes, supply correct terminal
state (at least one transition), with standard fixed code.
This premise is **not widely accepted** and conflicts with
the usual exponential SAT hardness conjectures. It is a
meaningful old fast-SAT alternative, not a consequence of
ordinary P≠NP, ETH failure, or generic OWF. It can be relaxed
to the fixed global bound
[
 \log_2\log_2(T(n)+4) \le C_0
   (\log_2\log_2(n+4))^k
]
for some standard constants (C_0,k) and all large n, or to
C1131's much broader variable-height condition. We do not
propose this as a consensus new premise. The purpose is
to pinpoint the real difference between an unguarded
statement and the marker-paid proof.

## 2. Explicit full-cut positive model (overlap with C1131)

Here is a simple directly-calibrated special case of the
previous stronger fixed-algorithm finite-orbit criterion.
In a standard ultrapower along a nonprincipal ultrafilter on
indices r, set (m=2^r) and
(b_C(r)=2^{2^{m^C}}) for fixed positive integers C.
Let (I) be the full initial cut of binary integers whose
actual bitlength is at most (b_C(r)) on an ultrafilter-large
set for some fixed C. This is not an FP term hull. It contains
**all** ambient words of any retained length, and all smaller
numbers than its members. Each fixed polynomial in retained
lengths still fits another (b_{C'}): for sufficiently large r
and any fixed k, (b_C^k\le b_{C+1}). Constants and sums are
absorbed by increasing C. Hence I is closed under LPV
functions, whose bitlength growth is polynomial.

Every ordinary bounded formula is absolute between I and
the ambient standard ultrapower: its bounds are retained and
every smaller number is retained. Therefore every standard
bounded induction instance holds in I. If the induction
premises hold but a retained counterexample exists, the
ambient least counterexample up to that point lies in I and
is a contradiction; likewise for prefix induction.
The substructure satisfies full T₂ (all bounded induction
levels) and true universal-open LPV, not arbitrary PA.
The old numerical sort and string sort restrict as in
C1131: every retained length has its actual all-one marker,
and canonical raw word encoding retains bit incidence.

Choose degree d at coordinate r equal to (b_1(r)), with
actual represented unary marker of length d. For any retained
input of length (n\le b_C(r)), the assumed native fast
algorithm has elapsed time
[
 \tau\le b_{C'}(r)
]
for some fixed (C') depending on C and the standard
algorithm. Indeed (\log\log(n+4)\le m^{C+1}) eventually,
so the runtime envelope bounds (\log\log(\tau+4))
by (m^{C'}). Quasipolynomial SAT has an even smaller
bound. Since for all fixed (C'), (m^{C'}\le 2^m)
eventually, (b_{C'}\le 2^d\le(n+2)^d).
Thus the literal capped clock exists. Its actual length and
the actual first terminal history have polynomial bounds in
n,d,τ, plus fixed machine metadata, so are all retained.
Actual witnesses of satisfiable inputs have polynomial
raw length and are retained. For unsatisfiable inputs
there is no ambient witness, hence also no retained witness.
The actual YES/NO sign is correct. Thus genuine D holds in
this full cut with the fixed A and one nonstandard internally
represented degree, in ordinary unguarded Paper V's exact
binary translation (using the known C1131 standard bridge).
Under standard P≠NP, standard soundness excludes D
provability; this actual model excludes (
eg D) provability.
This is conditional independence in full T₂ + true-U from a
fast-SAT hypothesis, **already subsumed by C1131**.

The shorter QP calibration may instead use
bitlength bound (2^{m^C}) and d=(2^m):
(log T(n)\le m^{Ck}\ll 2^m=d).
For the broader double-log envelope, reparameterize the
above construction with (s=2^m); degree (2^s), bitlength
(2^{2^{(\log_2 s)^C}}). This is the stable finite iterate
family (2^{f^j(s)}) with (f(s)=2^{(\log s)^k});
constants and polynomial overhead are absorbed by a later
fixed iterate. No input LogLog-payment predicate is imposed
in any of these cuts.

## 3. Direct finite-source (Herbrand) obstruction, no cut calculus needed

Consider the equivalent standard explicit **FP supplied-checker**
presentation of the conventional unguarded negative sentence.
Fix (mathrm{Term}(A,d,F,t)) where t consists of elapsed,
literal chronology and capped clock and sign. If the actual
first terminal reads YES then require a valid actual Val
witness; if NO then require no witness. Negating and putting
into prenex form gives the open matrix after quantifier
blocks (orall A,d\exists F\forall t\exists w\forall z):
for fixed legal A,d, the student must produce a marked F
and certify failure of every candidate terminal by
[
 \neg\mathrm{Term}(A,d,F,t)
 \;\lor\;(\mathrm{NO}(t)\land\mathrm{Val}(F,w))
 \;\lor\;(\mathrm{YES}(t)\land\neg\mathrm{Val}(F,z)).
]
No paid marker and no extra restriction on F length appears.
The old supplied-checker matrix is FP on the explicit
fields. This argument applies directly to that LPV open
presentation; an arbitrary replacement of the literal
old relational definition by a named checker requires
its justified proof transport. The full-cut §2 independently
handles the literal D through the previous standard bridge.

Suppose the true-universal-open LPV theory proved the
negative sentence. Specialize A to the actual fixed
fast SAT machine. The standard unbounded Herbrand
extraction (Li–Oliveira Appendix B.2, as used in ROOT2759)
yields finitely many actual FP student source terms and
adversary calls. Take a degree d represented by a unary
marker of length (b_1(r)). Use the following fixed total
standard adversary functions: on any legal marked F
return its actual correct first-terminal t with the
actual capped W if timely; else return dummy (there is a
defined finite answer in every case). For z return an
actual canonical satisfying witness if one exists, else
dummy. These functions need not be FP.

At each fixed finite stage of the extracted proof source,
the lengths already produced lie below some (b_C(r))
for all sufficiently large r. FP student terms preserve
this family by fixed polynomial length growth. The actual
fast machine's elapsed time on the next F fits some
(b_{C'}(r)) by the displayed runtime estimate and is
timely by (b_{C'}\le2^d). Therefore the adversary
really returns the actual first record and capped W,
with length in the family by polynomial overhead in
n,d,τ. Real witness replies also stay within the family.
This is a finite induction on the actual source DAG,
with all exponents fixed after the assumed proof.
Every valid marked proposal is met by a genuine timely
correct terminal, invalid/unmarked proposals fail the
guard, and for YES the returned z is an actual satisfying
assignment, whereas for NO no w can be satisfying.
Hence no source move makes the matrix true, a contradiction.
This is a direct source-proof argument for unguarded
negative nonproof under a fast algorithm, rather than a
new model assumption. The standard positive upper bound
does not follow from P≠NP alone.

In fact one can use the **existing C1131 finite-orbit
criterion** B directly in this Herbrand proof, without
any explicit QP assumption: for standard monotone native
runtime t(n), let H(n)=(n+t(n)+a+2)^C include actual
record and static metadata costs and squaring. Given
the assumed finite source, choose enough fixed H-iterations
to absorb every polynomial term and every actual
terminal/witness/clock-response length (degree m itself
is in the initial input budget). The C1131 hypothesis
provides arbitrarily large m with
(t(H^k(m))\le2^m) at that final fixed depth k.
Every legal student proposal is therefore timely with
degree m and all actual adversary responses fit the
same finite orbit. This reiterates the sufficiency of
C1131 by direct Herbrand reasoning. It is distinct from
a claim of necessity for arbitrary non-full models or
arbitrary proof-sensitive sources; a maximum runtime
at a given length need not be attainable by an FP
student term.

## 4. Comparison and exact checks

C1121 robust windows allow varying codes and common
polynomial-size descriptions in (typically) a polynomial
complete length cut. Robustly-often polynomial algorithms
on intervals [m,m^k] alone do not pay the potentially
exponential computation on all earlier inputs below m
in a full length cut. Conversely a fixed global QP upper
bound does not provide robustly-often P. C1131 already
proved equivalent exact/coarse finite-orbit criteria and a
strictly broader variable-height global fast algorithm
envelope, so our double-log construction is a transparent
special case, not new coverage or a new strongest upper
bound. The ROOT2759 P≠NP-alone result uses a logically
stronger explicit marker requirement; that marker makes
brute-force exhaustive histories affordable to a finite
source. The present theorem removes the marker by using
an explicit faster SAT hypothesis, not by discarding it
with no replacement. No known widely believed
additional hypothesis guarantees this bound; in particular
mere ETH failure or SAT in ordinary SUBEXP is insufficient
for the finite-iterate argument.

`Growth2762.lean` checks seven finite arithmetic lemmas:
base growth, square/exponential comparison, fixed powers
eventually below exponential, polynomial overhead in
b-family, exact timely bound with actual degree, capped
recurrence exact semantics, and actual terminal clock.
All seven ordinary axioms only, no sorryAx.
`controls.py` replays the real historical packed clock
builder/checker (not only abstract arithmetic) and checks
symbolic growth coordinates without materializing giant
tower lengths. No new native SAT machine is claimed
constructed; its existence is exactly the explicit
fast-SAT hypothesis, and standard polynomial-overhead
native simulation is mathematical. The ultrapower and
Herbrand arguments are external mathematical proofs
using older exact semantic bridges, not whole-machine
Lean model construction.

Primary/older references: C1118/C1121/C1131 in the repository;
Paper V §conventional SAT sentence; Li–Oliveira arXiv:2305.15235
Appendix B.2 for unbounded witnessing; Fortnow–Santhanam
*Robust Simulations and Significant Separations*,
https://arxiv.org/abs/1012.2034 for robust-window terminology.
No push; no BRCP variants.
