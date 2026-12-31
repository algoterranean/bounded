# R3381 — Proof-specific polynomial prefix of the conventional sentence

## Result (external proof reconstruction, finite kernel mechanically verified)

Write D for the original native signed total-decision sentence
`∃ e,u ∀ F,w ∃ z nativeQ(e,u,F,w,z)`. This is not a positive timeout
sentence. Here z contains the actual first terminal, unary elapsed and
degree fields, packed trace, capped clock, and positive assignment;
negative verdicts require the supplied w not satisfy F. No new payment
condition is imposed.

If a universal LPV theory proves D, its fixed finite Herbrand/KPT
extraction gives a finite causal disjunction. At stage i its candidate
c_i=(e_i,u_i) depends only on earlier challenges x_j=(F_j,w_j), while
receipt z_i may depend on the present challenge too. Restrict every
challenge to physical length at most n, including both marked fields.
Each fixed LPV term has polynomial length output, so a single polynomial
p bounds every candidate and receipt in this finite disjunction. If no
candidate of length <=p(n) answers all bounded challenges with bounded
receipts, choose a defeating challenge for the first candidate, then
for the second candidate computed from the first challenge, and so on.
Every disjunct fails, contrary to the extracted disjunction. Therefore:

**A proof of unrestricted D in this universal presentation implies
polynomial-size bounded-prefix solver/receipt existence, with a
possibly different solver at each prefix.** This conclusion is about
proofs, not arbitrary models of D and not negative-D proof extraction.
The `FiniteProof3381.finite_prefix` theorem verifies the finite
adversary argument abstractly, including separate candidate/receipt
bounds. For any standard n the chosen code can be hardwired and the
genuine deterministic run unrolled to p(n) steps. On all bounded raw
formulas it returns the correct sign: for a satisfiable formula use the
actual Val witness as challenge, while for an unsatisfiable one no YES
receipt exists. Thus ordinary SAT has polynomial-size circuits. The
same prefix enlarged by a fixed polynomial covers actual self-reduction
children, yielding nonuniform witness circuits. This external
consequence is already implied semantically by P=NP in a sound theory;
the useful additional feature is that the terms and polynomial budget
come from the fixed proof, not from an assumed standard solver.

The internal theorem needs the actual universal presentation, provable
physical length bounds for extracted terms and representable bounded
challenge pairs; the independent Lean kernel does not claim to
formalize Herbrand's theorem or the complete historical object syntax.
Buss conservation and Parikh for stronger theories are a separate
route, not asserted by this finite universal kernel.

## Proof-specific EF/advice route (external construction)

Cook–Krajíček, *Consequences of the provability of NP subseteq P/poly*
(2007), Definition 6.7 and Theorems 3.4,6.8:
https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf .
Here the relevant finite disjunction has the candidate output before
each challenge. Since z_i depends on current x_i, use a preceding
candidate Y_i storing c_i, stage i and preceding challenge history.
One fixed open formula computes the appropriate *fixed* LPV term z_i
on Y_i and current x_i and then checks nativeQ. There is no arbitrary
term interpreter. All fields have polynomial physical length. Under
Cook propositional translation of the fixed extracted proof one obtains
the finite disjunction B_{n,l}. Advice selects the least tautological
prefix i, among the fixed l possibilities. Minimality provides
falsifying earlier challenge strings; substituting these as constants
makes the i-th candidate fixed and its receipt term the remaining
formula of the current challenge. Pad repeated disjuncts if the
presentation requires a power-of-two l.

For tautology T, use the standard Tseitin reduction of its negation
to the actual raw CNF; use prefix size n enlarged by the usual fixed
polynomial so all actual challenges are covered. At this fixed raw F
choose any concrete assignment w0. Evaluate the last receipt term
at w0. Since F is UNSAT and the advised prefix is tautological,
this is a genuinely accepted NO receipt, with known reference trace
and elapsed t0<=p(n). For any candidate accepted receipt with symbolic
challenge w one can prove sign equality without computing the timed
bit for unrestricted binary/unary degree:

* There are only polynomially many candidate field lengths and elapsed
  positions up to p(n): a fixed number of packed fields, with unary elapsed.
  Enumerate length cases; reject static parse/rank/marker failures and
  slice the remaining record fields by explicit offsets.
* At each candidate horizon t, unpacked initial state, heads and all
  cells are fixed. For each row j<=min(t,t0), once previous row matches
  the concrete run, its unique selected transition and input/work scans
  are concrete. Local onehot, trit and transition checks imply each
  successor bit, including unchanged cells. The candidate rectangle
  can be shorter than the reference, but all visited cells at common
  steps lie within it, by the unit head-motion bound. For a longer
  rectangle, additional unvisited cells are blank.
* These implications have polynomial-size propositional derivations:
  fixed code and input, explicit onehot/trit rows, fixed number of
  tapes; enumerate positions/finite scan patterns as needed. In
  locally transparent Q checker circuits each selected implication
  is obtained by specializing its local checks at the known preceding
  reference row. Propagating each next bit is a unit-resolution proof.
  If t<t0, the final row is still live, contradiction; if t>t0, an
  intermediate row is already terminal, contradiction; at t=t0,
  a claimed YES contradicts the fixed NO state.
* Actual signed Q then forces not Val(F,w). The explicit Tseitin
  lift of a putative falsifying T assignment gives a contradiction.
  This is a polynomial propositional proof of the advice implication
  for each named tautology. EF can combine the polynomially many
  field-length cases and local implications. A full mechanically
  checked Q checker circuit-to-local-clause derivation and Cook
  translation/p-simulation are **not** supplied here.

This avoids the former invalid shortcut of assuming the general
variable-degree timed sign bit is FP. The fixed reference physical
trace is obtained from the actual proof term on one concrete
challenge. It also identifies precisely where a compiler-specific
propositional proof audit is needed. Historical source:
`PaperI.lean` checkPackedTrace -> unpackTrace -> checkWireTrace ->
checkRows and `NativeOuter2998.nativeQ_sound`.

**Important calibration (prior C1139 and A2814):** It is false to
treat non-p-boundedness of every broad CK advised EF proof system as
a credible extra premise in the P=NP world. Indeed an actual FP SAT
solver under P=NP has a true universal-open correctness law C. Take
the trivial two-stage selector with one branch C and the other
tautological, so advice selects the appropriate prefix; specializing
the true solver law gives polynomial proofs in a broad advised
system. Thus P=NP plus nonpboundedness of all such broad systems is
incompatible; no nonvacuous independence conclusion follows. The
construction above concerns the narrower *proof-derived native SAT
prefix* source. A restricted-source lower bound would still need
independent justification; ordinary EF nonpboundedness alone does
not yield it. No conventional D or ¬D nonproof assertion is made in
either truth scenario. In particular P≠NP excludes a sound proof
of D already; the substantive missing side there remains ¬D.

## Mechanical checks

`FiniteProof3381.lean`: three successful standalone Lean 4.26
principal checks; only ordinary Lean axioms (no sorryAx). In addition
to finite_prefix, same_state and first_terminal_unique prove the
abstract deterministic first-terminal comparison for differing
horizons.

`controls.py`: actual historical dense five-work-tape code with
q=1,2,3,5,8, genuine marked NO Q via original packed trace/clock
Python cross-checker; reference step has actual writes and moves.
For each horizon 1 through t0+2, explicit physical-row bit
implications propagate all common row bits by unit checks and clash
with either early terminal, late live, or wrong-sign requirement.
29 cases, 13,775 propagated bits (including initial units);
actual trace and dense code sizes printed. This is **selected local
clause fixture generation**, not a complete independent clause
compiler from arbitrary symbolic Q, and not an EF certificate
checker for the full Cook translation. The fixtures illustrate why
the finite reference argument does not need generic timed-sign
computation. Negative receipt uses malformed/unsatisfying actual
raw challenge; the codes need not solve SAT globally, as the local
checker lemma does not require global correctness.

No new cryptographic or complexity assumption, no auxiliary
ordinary D formulation.
