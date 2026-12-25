# Paper I, thm:revdfa — Cycle 1066 exact finite-promise reversal

All ten new modules compiled under pinned Lean 4.26.0. 54 printed theorem
axiom reports; no sorryAx, custom axioms, or new theory axioms. The sources
are frozen and separately dispatched to independent audit.

- PaperIDFASyntax (4): literal bounded one-hot relational DFA transition
  matrix, valid tables, genuine raw and 0^a1^b supplied run arrays, final
  acceptance. Genuine raw length is explicit; string bits beyond it are
  excluded in RUN. This represents arbitrary trailing zero words in the
  old language. Promise words use their direct bounded bit predicate.
- PaperIDFAUnique (5): actual bounded induction in every model of V0,
  row uniqueness, genuine supplied run uniqueness and acceptance
  uniqueness. No iteration of an arbitrary nonstandard number in Lean Nat.
- PaperIDFASplice (6): actual V0 comprehension for selected deletion;
  rectangular addressing, every seam and remaining successor, actual
  shorter accepting witness, PHP -> NFin.
- PaperIDFACycle (8): exact internal negation-PHP injection construction,
  cyclic up/down matrices with total default outside image, onehot rows,
  actual singleton accepting set.
- PaperIDFAResidue (6): total/unique explicit piecewise numeric residue in
  arbitrary V0 models, no recurrence assumption or hidden subtraction;
  final zero iff a=b.
- PaperIDFAResidueStep (4): exact local successor/predecessor at ordinary
  increment, zero wrap and decrement.
- PaperIDFAInjectionRun (4): actual bounded-comprehension full represented
  promise run array from injection, valid cyclic DFA correctly decides
  every promised input, exact semantic NFin <-> PHP.
- PaperIDFASentences (8): literal full closed PHPFormula, NFinFormula and
  WFinFormula, exact semantics.
- PaperIDFAReversal (5): literal_nfin_iff_php in every arbitrary model
  satisfying the actual V0 axioms. standard_php by finite cardinality
  in genuine standard canonical model; standard_literal_nfin. WFin implies
  NFin and therefore PHP.
- PaperIDFARun (4): literal full RUNFormula and semantic equivalence;
  actually constructs the promise word and genuine run from RUN;
  RUN together with PHP implies WFin, using the splice or initial wrong
  rejection.

Headline exact progress: the N_fin <-> PHP reversal is proved semantically
for the literal closed sentences in every V0 model, including standard
truth. This is stronger than a standard-Nat simulation of the proof
skeleton. The custom syntactic calculus completeness/proof construction
has not been checked; do not claim a checked derivation in that calculus.
PHP's Ajtai unprovability in V0, and VTC0/VNC1 provability, are cited
mathematical background, not newly mechanized this cycle.

Remaining thm:revdfa: RUN -> NUMONES -> PHP with actual represented
counter run and exact formalized PHP proof; RUN <-> SinglePATH actual
layer/source construction and projection; W_fin/W_L/W_L^2m reverse
product construction and extraction (requires arbitrary represented
word parser, length and balance counters), bounded-length and arbitrary
word witness variants; actual distinct-prime model nonproof and standard
truth of W variants. Do not claim all of thm:revdfa or any new class
separation. The fixed prime model results for MFV remain intact.
