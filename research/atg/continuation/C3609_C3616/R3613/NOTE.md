# R3613 — an output-sensitive diagonal for proof-derived witnessed false-NO refuters

## Scope and main consequence

No new consensus-premise ordinary independence theorem is proved.
G3606's exact split does, however, give a cleaner uniform computational
obligation for any arbitrary finite classical source for ordinary ¬D.
Unlike the local-consistency violation in A3198/A3206, its output is
one actual falsifying SAT instance with a verifying assignment. This
supports a direct output-sensitive self-specialization lower bound,
without needing to repair a triple of decision errors. The lower
bound is on refuter runtime itself, not a general SAT lower bound or
an arbitrary proof normal form. The physical simulation/efficient
self-code specialization interface is the inherited external one of
A3206 and ROOT2855; no new arbitrary native compiler is claimed.

## 1. Uniform promised false-NO refuter from a hypothetical proof

Use the literal historical D, paid B(E,D,F,T,a) and split of G3606.
Take U to be its actual intrinsic true universal-open theory. Assume
U proves ¬D. Fix one finite Herbrand source from the checked split,
including all baseline calls and all concrete open tests, flattened
in a causal order and respecting consistency on equal raw formulas.

Input a legal native deterministic decision code E, positive unary
degree carrier of physical length d, and a deterministic witness
readback convention for YES (e.g. a fixed program extracting a marked
assignment from the actual terminal tape/history). Promise:

1. Every nonzero raw input F has a real first terminal record within
   (|F|+2)^d. The actual degree carrier and full clipped clock are
   paid, not a binary elapsed shortcut.
2. Every YES has a correct original Val assignment recoverable by
   the supplied convention. NO is not promised correct.

Compute the source's successive queries on these inputs, replay E
and provide true baseline outputs, retaining exactly the same pair
on a repeated raw key. Read back the actual witness on YES; on NO
use the actual zero baseline assignment, not the marked empty word.
The zero-input guard is handled as in G3606. Each query terminates on
the promised input. Evaluate all extracted tests. Since no genuine
baseline test can fail, the contradiction forced by the finite
source must be a concrete F,T,w with B(E,D,F,T,0), F≠0 and
Val(F,w). Return (F,w), optionally keeping the actual physical
record. By G3606's checked complete fiber/uniqueness this is an actual
false NO, not a timeout, unrelated clause or malformed witness.

Thus there is one **uniform deterministic** partial algorithm R on
all code/degree pairs (and specified readback convention), total on
the above promise. This follows from the arbitrary fixed finite
source, not from a restriction on its syntax. We need not decide
membership in the promise. The physical runtime can be enormous
as d varies, so no FP in variable d assertion. If we restrict to
codes of fixed witness-output implementation and fixed exterior
runtime degree, ordinary actual replay gives the earlier A3198
polynomial-parameter scope. The readback is part of a promised
implementation: it cannot be assumed for arbitrary decision codes.

## 2. Output-sensitive diagonal (external, exact compiler scope)

The following applies to *any* such R, whether or not extracted
from a proof. Fix R and parameterized self-specialization templates
as in A3206: regenerate own actual legal native E_d from binary d
and one fixed template (length and initialization cost polynomial in
log(d+2)); the fixed witness readback program projects the marked
witness retained at successful termination. If a readback code is
part of the R input, it is fixed in the template as well. R receives
the actual unary degree of length d, regenerated internally. The
ordinary native simulator is charged for actual physical data and
fixed polynomial overhead. This is an external standard encoding
assumption already used by A3206, not a proof inside bare PV.

For sufficiently large d construct the self-specialized E_d.
On input F of length n set

    b_d(n) = (n+2)^floor(d/C),

for a fixed sufficiently large exterior C. Simulate R on the exact
own native code E_d, degree d and stated readback for at most b_d(n)
steps on R's fixed reference machine, with a real clock counter.
If this simulation terminates and returns a parsed (G,w), check
G=F and actual original Val(F,w). Return YES and retain w iff both
checks pass; otherwise return NO. All inputs have actual terminal
sign; invalid SAT encodings and malformed R results cannot give
false YES. The wrapper is allowed to time out its *internal* R
simulation; it itself must always finish. Its actual physical
elapsed and terminal readback are not the inner reference step cap.

One fixed polynomial bound on specialization, input/degree
initialization, counter operations, R simulation overhead, result
parsing and original Val yields a bound of the form

    c0 (b_d(n)+n+d+2)^c1.

Here d is the physical unary length; the counter itself needs
O(d log(n+2)) bits, not a preallocated b_d(n) tape. Choose C>2c1
sufficiently large. For all sufficiently large d, b_d(n)≥n+d+2
for all n≥0 after harmless increasing constants; the bound is
≤(n+2)^d. For witness readback the wrapper's output is physically
retained, hence accessible from actual native terminal tape/trace.
Accordingly E_d belongs to the promise. This is true even if the
unclipped recursive invocation of R would never return: the
simulator is clocked. R must in fact terminate on this E_d,d
because its guarantee applies to the promised actual E_d.

Write (F_d,w_d) for R's actual returned false NO, n_d=|F_d|, and
τ_d for its actual reference-machine running time on E_d,d.
If τ_d≤b_d(n_d), E_d on F_d finishes precisely the computation
of R on that same E_d,d. Determinism and the use of the *exact*
own native self-code ensure its result is (F_d,w_d), independently
of all internal simulator history. Since Val(F_d,w_d) is true,
E_d must terminate YES. This contradicts the promised returned
false NO, by actual first-terminal uniqueness. Hence

    τ_d > (n_d+2)^floor(d/C) ≥ 2^floor(d/C).

This bound is on the runtime relative to the refuter's own chosen
counterexample length; it is stronger in form than a bound only
in terms of code length and degree, although the uniform lower
bound above by itself is weaker than the exp(o(d log d))
obstruction of A3206. It is independent of the truth of P≠NP,
conditional on existence of R and the efficient compiler premise.
No recursion oracle or future challenge is available to E_d: every
operation in the wrapper is an ordinary bounded simulation.

Optionally adapt the prior A3206 small-input branch: if n≤d,
run actual exhaustive SAT with witness retention and correct NO,
otherwise use the wrapper above. For n sufficiently large in this
small-input branch, physical exhaustive time ≤poly(d,n)·2^{O(n)}
fits (n+2)^d; finite small n can be handled by fixed tables, and
poly(d) initialization fits 2^d for large d. The same actual
readback convention handles both branches. Then the returned
false NO must have n_d>d, and still τ_d>(n_d+2)^floor(d/C), thus
τ_d=exp(Ω(d log d)) at minimum. The optional branch is only an
ordinary compiler/time argument, not a new native implementation.

This rules out any total promised refuter with runtime
poly(|E_d|,d)·(n_d+2)^{o(d)} on *all* sufficiently large such
self-specialized inputs (the fixed polynomial factor cannot
absorb the lower power as d→∞). It would likewise rule out a
proof-derived source admitting that resource bound. Arbitrary
actual finite sources are **not known** to admit it: even one
source term may read a long physical unary elapsed carrier or
trace and perform a polynomially larger computation than the
candidate E_d's local clock, and subsequent queries may grow.
For a source extracted from U, fixed rounds of polynomial actual
receipt processing can have exponent much larger than d.
No transfer from the output-sensitive lower bound to absence of
arbitrary classical negative-D proofs without a further independent
resource theorem. In particular ordinary OWF, PH noncollapse and
P≠NP alone do not give that theorem. The universal upper-bound
routes of R3597/ROOT3599 remain separate sufficient conditions.

## 3. Prior work and modern results checked for applicability

A3198 derives total local sign-consistency refuters with fixed
exterior clock from arbitrary finite source (including actual paid
histories). A3206 uses efficient self-specialization to exclude
cross-clock local refuters of exp(o(d log d)) time, via three-query
repair. ROOT3215 gives exact exterior-clock total fault search
classification. The present proof uses G3606's exact witnessed
false-NO split to replace the triple-repair step by literal witness
validation, deriving the output-sensitive inequality; not a claim
that ordinary recursion diagonalization is new.

Primary [Chen–Jin–Santhanam–Williams, Constructive Separations and
Their Consequences](https://doi.org/10.46298/theoretics.24.3),
TheoretiCS 2024, §5, supplies constructive refuters under P≠NP in
standard fixed-code, infinitely-often senses; it does not supply
a uniformly total witness-certified refuter on variable-degree
codes with the forbidden output-sensitive runtime above. ROOT2775
and R2769 show why ordinary crypto plus derandomization may instead
supply fixed-exterior-clock refuters; absence of these is not a
well-supported premise.

Primary [Khaniki–Pich–Sokolov, Efficient Adversaries](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.8/LIPIcs.CCC.2026.8.html),
CCC 2026, Thm.11, assumes canonical EF pair hardness and provably
constructive anticheckers to obtain an adversary-to-algorithm
consequence for EF proof tasks. Its actual game queries propositional
proof formulas; its efficient adversaries are not arbitrary
ordinary native SAT decision-code baseline teachers. Primary
[Pich–Santhanam, Towards P≠NP from Extended Frege Lower Bounds](https://eccc.weizmann.ac.il/report/2023/199/),
uses witnessing axioms and self-provability of circuit upper
bounds. Neither result gives the missing output-sensitive runtime
normalization of arbitrary finite classical sources or proves
ordinary ¬D unprovable. No claim that the modern result yields
P≠NP-only independence or a known credible added hypothesis.

## 4. Checked evidence

FalseNODiagonal3613.lean verifies five generic finite semantic and
arithmetic lemmas: wrapper YES soundness, exact valid self reply,
false NO forces timeout, power budget and minimum exponential time.
All clean standard axioms, no sorryAx; no theorem proving self-code
existence or external proof-theoretic extraction in Lean.

controls.py performs 560 historical raw Val candidate cases,
24 timely verified same-input YES, 16 same-input false-NO only
late cases, 312 timely mismatch/invalid rejects. It additionally
checks 12 physical native Q baselines and 5 actual witnessed false-NO
challenges with explicit real terminal tables. These are differential
finite fixture controls, not the wrapper's actual self-specialized
native table. In particular the baseline challenge uses actual
zero/unmarked word (not a marked empty assignment, which can satisfy
an empty conjunction). No commit or push.
