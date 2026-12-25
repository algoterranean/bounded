# C1093 final adversarial review: native compiler and checker

## Verdict

The remaining native-TM obligations are real, and I found no existing generic
compiler/simulation theorem in the frozen PNP sources or pinned Mathlib that
closes them. I recommend stopping the research loops at the checked C1092
boundary, rather than declaring a full native complexity-class theorem or
continuing isolated implementation variants. This review added no Lean
declarations and modified no historical source.

## Exact verified statements

Independent restored-cache check on Lean 4.26.0, Mathlib commit
2df2f0150c275ad53cb3c90f7c98ec15a56a1a67, produced the following
actual signatures (namespace prefixes abbreviated):

- CompletePassCompiler1092.completeQuery_exact, for every ClockVerifier V,
  raw x, and every d >= 2:
  (completeQuery V x).bits = nativeQuery V x AND
  acceptedCount d (completeQuery V x).bits = nativeCount V x.
- CompletePassCompiler1092.completeQuery_polynomial:
  forall V, exists p, forall x,
  (completeQuery V x).ticks <= p.eval x.length.
- CompletePassCompiler1092.completeNativeOracle_polynomial:
  forall V, exists p, forall x O, if every actual emitted request has an
  answerOK oracle reply, the decoded CRT answer equals nativeCount V x
  AND (completeNativeOracle V x O).ticks <= p.eval x.length.
  Oracle computation itself is not timed.
- ClassBoundary1092.class_exact_boundary:
  given arbitrary p and triple : Bool, the resulting InHashP/HashHard and
  InModP/ModHard statements follow from two remaining implementation facts:
  (hc) forall W : ClockVerifier, CleanPolyTimeFunction (nativeQuery W);
  (hw,hv) a ClockVerifier V whose width is identity
  and for all x,w of equal length, clockAccept V x w =
  (fixedBitVerify triple x w).1.

All four checked statements depend only on standard Lean foundations
propext, Classical.choice, Quot.sound. None depends on sorryAx.
The first two are exact count preservation and explicit measured
scan/pass complexity, not just a polynomial output-length bound. Their
combination does not derive (hc) in the project's physical machine model.

## Why the existing reusable machinery does not discharge the premise

1. Frozen PNP/TM/CleanTransducer.lean: CleanPolyTimeFunction f = existence
   of one fixed finite TM and polynomial p with CleanComputesWithin for
   every input. The latter means a native PNP.TM.steps trace reaches
   accepting halt with entire tape TapeEquiv to initTape (f input).
   CleanPolyTimeFunction.comp has both component clean witnesses as
   hypotheses. It cannot compile a Lean recursion or a counted abstract
   scan trace into either witness.

2. Frozen PNP/TM/FramedFor.lean: Body contains machine : TM n,
   emit, stride, runtime, and an actual uniform prepared-tape execution
   theorem. Frozen PNP/TM/FramedSourceLoop.lean: run takes an actual
   M : TM n and hbody : forall i < count, forall frame, exists k <=
   bodyBudget, steps M on marked data i frame k is an accepting halt on
   marked data (i+1) frame. It supplies the real outer loop with overhead
   count*(bodyBudget+2*count+4)+2. Useful for implementing another body,
   but the missing exact body itself is an explicit hypothesis. It does
   not turn any total list recursion with symbolic ticks into machine code.

3. Frozen PNP/TM/UnaryRegisterProgram.lean: Program is done, add a fixed
   source field, offset a fixed natural value, save. machine and run
   and polynomial bounds are actual, but only for this finite syntax and
   prepared unary register tapes. MarkedPolynomial extends actual fixed
   polynomial evaluation. Neither expresses the full structured circuit
   compiler, list/record traversal, field lookups, parser/OR-tree construction,
   true 3-CNF generation, weight-row accumulation and output cleanup.

4. Frozen PNP/Intuitionistic/TotalSATReduction.lean:
   clean_polynomial_time proves CleanPolyTimeFunction BoundedSAT.reduce;
   inNP_has_clean_reduction returns some f with clean time and a language
   equivalence to the frozen arithmetic SAT word. That map emits a
   different normalized SAT encoding from bounded NTM acceptance. The
   exported theorem is satisfiability (existence), not literal equality to
   nativeQuery or a parsimonious fixed-width accepting-certificate bijection.
   Substituting it would need new representation/count-preservation and
   compilation results, and would not prove (hc) for the existing function.

5. PaperIConventionalPreparedTrace.lean, PaperIConventionalSimulation.lean:
   prepared_first_terminal and single_tape_simulation_exact are real
   physical simulation results, no nonstandard axioms. They simulate
   a *supplied legal* PaperI.Native .decision code with actual
   first-terminal rows and bounded runtime. The theorem conclusion is inP L
   after matching the final accept/reject state, not a general string-output
   CleanPolyTimeFunction. The underlying initializer and dispatch program
   target the recorded five-work-tape decision code. There is no theorem
   compiling arbitrary recursive Lean bit-pass/list programs to that code;
   nor a clean-output theorem for the entire query producer via this route.
   Paper II's SourceModel.Routine similarly requires a genuine legal
   .search code and uniform stopping guarantee, and its iteration compiler
   requires real supplied generating and transition code.

6. Pinned Mathlib Mathlib/Computability/TMComputable.lean defines
   TM2ComputableInPolyTime with an actual FinTM2 witness and an output/time
   property. In the exact pinned source, TM2ComputableInPolyTime.comp is
   a proof_wanted statement (not a checked closure theorem).
   TuringMachine.lean's TM2to1.tr_respects and tr_eval_dom give qualitative
   reachability and termination preservation; no polynomial quantitative
   transfer or equality to PNP.TM fresh input/output tapes was found.
   There is no existing PNP bridge for TM2. The Kleene-diagonal universal
   simulation in PNP/TM/SMN.lean is explicitly a private axiom with a
   different acceptance interface and cannot populate a clean function
   witness; we cannot use it to bypass the no-new-axiom condition.

## Remaining work if reopened later

For the literal function nativeQuery V, establish one fixed finite machine
(for each V) with all-input accepting halt, clean output and a polynomial
native transition bound. One route is implement the complete pass compiler
in a small finite-state multi-register language with concrete machine
configuration, frame invariants and bounded step simulation, then prove a
single reusable physical simulation theorem to PNP.TM, including
initializer/cleanup. Another route is direct composition of PNP's existing
framed operators, with machine-level lemmas for each unimplemented whole
body. These are substantive machine-engineering/formal verification projects,
not one lemma obtained from a size bound. For membership, supply the second
fixed physical native machine accepting exactly fixedBitVerify on the
identity-width padded witness input. Existing actual token/word parser and
arithmetic primitives help but the complete raw-query preprocessing/loop/
accumulator and native end-to-end acceptance still require their final
machine theorem. Do not confuse a standard textbook polynomial-time
argument about the explicit algorithm with checking that argument in this
particular physical semantics.

## Reproduction with restored pinned caches

At the cloud archive root, set the environment (or adapt to the portable
repo's replay instructions):

    root="$PWD"
    export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
    export LEAN_PATH="/tmp/audit1092:/tmp/audit1091:/tmp/audit1090:/tmp/pnptotalsat1065:/tmp/rebuild1052"
    cd "$root/.local/mathlib/mathlib4"
    cat >/tmp/review1093.lean <<'LEAN'
    import PaperIVCompletePassCompiler1092
    import PaperIVClassBoundary1092
    #check ATG.PaperIVCompletePassCompiler1092.completeQuery_exact
    #check ATG.PaperIVCompletePassCompiler1092.completeQuery_polynomial
    #check ATG.PaperIVCompletePassCompiler1092.completeNativeOracle_polynomial
    #check ATG.PaperIVClassBoundary1092.class_exact_boundary
    #print axioms ATG.PaperIVCompletePassCompiler1092.completeQuery_exact
    #print axioms ATG.PaperIVCompletePassCompiler1092.completeQuery_polynomial
    #print axioms ATG.PaperIVCompletePassCompiler1092.completeNativeOracle_polynomial
    #print axioms ATG.PaperIVClassBoundary1092.class_exact_boundary
    LEAN
    lake env lean /tmp/review1093.lean

For full source replay use the archived replay-paperiv1092.py and exact
manifest; this targeted review imports the independently replayed artifacts
and checks their real theorem signatures and axiom sets, not a fresh full
checkout recompile. Cloud restored original and C1092 ZIP hashes, all 6649
manifest entries, official Lean binary, pinned Mathlib, Hall and complete
PDeriv supplement; all targeted checks succeeded. The archived
C1092 audit remains the source for complete independent theorem counts.
