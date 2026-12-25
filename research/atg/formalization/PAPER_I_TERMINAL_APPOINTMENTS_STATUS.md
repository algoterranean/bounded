# Cycle1043 — Paper I literal terminal/ambient appointment mechanism

Five new modules, 35 checked theorem declarations, pinned Lean 4.26.0.
All final module compilation audits succeeded without warnings/errors or
sorryAx, and each theorem depends on only standard Lean classical axioms
(or a subset): propext, Classical.choice, Quot.sound. See
PAPER_I_TERMINAL_APPOINTMENTS_AXIOMS.txt.

This cycle is aimed at the main parity/terminal theorem and its clock-free
companion in PAPER_I_Trace_Independence_Rev941, lem:appointments,
thm:parity, prop:noclock, not a grammar variant. The following are
kernel-verified milestones, not yet the complete manuscript theorem.

## Actual terminal decision record
PaperITerminalFormula (11). The actual old-language bounded formula
firstRecord v is a conjunction of the checked literal 972-row decision
table and chronological trace matrix, positive elapsed time, live
states at every strict earlier row, and the actual YES or NO flag at
the final row. Formula scope is four scalar and three string slots.
firstRecord_sound proves from arbitrary checked numeric/string data
that the code parses, q and its rank width are exact, F is the marked
raw input, Z is the actual packed chronological wire record, each row
decodes, the actual firstTerminalRows relation holds and its final
configuration has precisely the requested verdict. Conversely
firstRecord_complete constructs an actual packed witness from genuine
firstTerminalRows with the selected verdict. No supplied code-validity
assumption is needed for soundness. The standard_firstRecord_functional
theorem gives equality of elapsed times and verdicts for ANY two
such records of the same actual code/input, even when their rank,
elapsed-time-dependent tape layouts and other witness data differ.
The proof uses actual checked trace projection, preserves the state
of every common row and proves contradictory live/terminal bounds
if one candidate first-terminates earlier. This removes the hazard
of applying a single-horizon uniqueness theorem across two horizons.

## Actual ambient YES and represented agreement
PaperITerminalAmbient (9). Record uses the literal pure bounded
firstRecord formula. Verdict existentially quantifies the real
record fields, and Yes means existence of a genuine YES record.
record_map and verdict_upward use checked bounded-number
absoluteness of any witness-closed hull embedding. record_los
and ambient_record_functional prove actual quotient coordinate
transfer and functionality; ambient_yes_los proves the unbounded
existential YES equivalence by actual choice of coordinate
certificates. No computational assumption or shallow selection
function is used (the witness choice is external and not a hull name).
represented_verdict_agrees proves the actual ambient YES proposition
iff the represented genuine verdict is YES, conditional on the
represented history. It does not infer a NO history merely from
the absence of ambient YES. standard_appointment proves the three
way actual terminal boundary disjunction. appointment_contradiction
implements the final local contradiction using actual terminal YES
and represented correctness, conditional on represented prefix CNFs,
initial history, one-row extension and full omission, and a retained
appointment. It does not assume SAT is ambient-absolute.

## Countably many appointments
PaperIAppointmentSeed (3). finite_schedule selects actual ambient
YES boundaries for each finite standard list of candidate terms
depending only on prior appointed numbers. simultaneous_seed
constructs actual sequences whose budget grows, all appointment
numbers are bounded, every separately enumerated actual omitted
object constraint and selected boundary holds eventually in the
same free ultrafilter. The premise is uniform finite omission for
all bounded numeric choices, exactly separated from the finite
appointment construction; no proof of that premise for the complete
advice-aware language is claimed. selected_los transports each
three-way disjunction to actual ambient YES predicates and numerical
bounds of the four coordinate inputs, not an opaque named oracle.
PaperIAppointmentFair (7) defines an explicit injected schedule with
slot(i) >= the support of candidate i, every candidate assigned once,
no self-dependence, harmless dummy stages. fair_simultaneous_seed
combines this schedule with simultaneous omission and actual
terminal appointment existence. Source terms are represented by an
externally supplied enumeration/evaluator with a finite advice
prefix; this is not yet a compiler for the concrete advice-enriched
resource-program syntax or a finite lower-bound proof for it.

## Original supplied clock
PaperIClockedTerminal (5). clockedRecord uses the actual original
bounded clockFormula with base raw input length + 2, positive
unary numeric degree and the same elapsed time as the first record.
There is no unbounded power term in the source syntax. clocked_standard
proves exact existence iff the actual first record holds, d>0 and
t <= (n+2)^d. drop_clock and clocked_to_clock_free are valid in
arbitrary models with no clock-comparison absoluteness premise.
genuine_clocked_agrees uses the true supplied record to identify
the ambient clock-FREE YES bit; this is the manuscript's stronger
clock-free obstruction route, not an assertion of ambient
clock-comparison agreement.

## Remaining exact proof obligations

1. Instantiate the countable sequence with the actual named restricted
   shallow resource-program language with finitely many bounded numeric
   appointments. Establish uniform finite avoidance there using the
   existing modular lower result and exact finite polynomial enumeration
   of the bounded advice tuples; then construct the actual named hull
   and transfer the full separate subpower grants. Existing guarded
   hulls do not name arbitrary appointed numeric sequences.
2. Complete actual internally represented raw prefix-CNF constructor,
   ordinary SAT verifier equivalence, initial packed history and one-row
   extension in that hull. The appointment theorem leaves precisely
   those represented hypotheses, and never substitutes ambient SAT.
3. Wire the exact closed old-language UDec and TD wrappers and terminal
   predicate/valid raw code/SAT formulas to these results and proof
   soundness. The literal terminal and clock *matrices* are now checked.
   Neither full main parity positive nonproof nor the main internal
   implication independence is claimed or deduced yet.

Reproduce in pinned Mathlib project with LEAN_PATH containing prior
PaperILiveProof, NonstandardStrings, ChoiceHull, TwoSortedProof builds:

    for m in PaperITerminalFormula PaperITerminalAmbient PaperIAppointmentSeed PaperIClockedTerminal PaperIAppointmentFair; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean" || exit
    done

Source SHA256:
1baa93f5e3345212cbc8271d5639f3d4a1fe2a9e90f79913eb0d4415caf79642  PaperITerminalFormula.lean
9b5e25a2a25c5e984b941f2ed4801afc28f858ff8325e1640baa05e268f173b1  PaperITerminalAmbient.lean
97c1f1919566bfb01b4871943a27d2eee00bac2b7ff5a9067aebe258f481b688  PaperIAppointmentSeed.lean
8f0dac6f09d0524492c2821e10b69ca842eaaa0c63d7d6dd44bb7d6026c8c21a  PaperIClockedTerminal.lean
2bd8ad977e7a5f4001b2d0123e5b1da1b4c46dc153f924b94eeebe71005a409a  PaperIAppointmentFair.lean
