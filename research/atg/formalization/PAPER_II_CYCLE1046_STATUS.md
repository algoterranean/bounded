# Paper II Cycle 1046 — exact bounded parser

Pinned Lean 4.26.0 / pinned Mathlib. Four verified modules, 20 added
theorems; every theorem's printed dependencies are standard
propext/Classical.choice/Quot.sound only. No sorry or extra axiom.

* `PaperIIFormedVerifierStep.lean` (2): explicit old bounded-number
  formula and exact graph semantics; literal token tests, assignment
  bit, width and buffer phase. Actual mixed-radix encoding.
* `PaperIIFormedVerifierTransition.lean` (7): step_formula_actual is
  exactly the existing genuine raw binary CNF parser transition under
  the current bounded state. No guessed trace or supplied verdict.
* `PaperIIFormedVerifierRecursion.lean` (6): actual intrinsic CN formed
  Code recursion, with state represented by length of a unary string,
  up to 140 times marked assignment length. next_bit gives the
  unique actual next state, using the old bounded formula compiler.
* `PaperIIFormedVerifierComplete.lean` (5): inductive exact simulation
  of every original marked input bit; run_verifies gives iff the
  original rawV, including malformed formula/assignment and empty raw
  CNF. Empty raw CNF has a nonempty marked representation and is not
  disallowed; initial wide bit is exactly true when assignment empty.

These results provide the mathematical implementation of the exact
finite checker, not a native machine compilation theorem and not yet
an end-to-end independence proof. The remaining source-model
closure assumptions (CNClosed, MarkerClosed, CanonicalClosure,
actual LCC source witnesses, and native resource correspondence)
must be instantiated; independent P≠NP-only implication open.
e18895e968de93685c089c78cadf6c47caa6768edf2c8d0458fd486ef4fc6a9c  PaperIIFormedVerifierStep.lean
dd30504752878c16d37d443df28a3cb3391fca7b0026fdc795eaf92e81113850  PaperIIFormedVerifierTransition.lean
ecc17d4d4426c4a2ae8d1aad7373ac2b2e79eb3975ab6a8304c1a0986b43396f  PaperIIFormedVerifierRecursion.lean
73dfc699c4fe394facbfa6a848f3c2451b64877b73858ac8d92755b17f2e6c35  PaperIIFormedVerifierComplete.lean

**Final milestone: all four names now instantiated.**
`PaperIIFormedVerifierName.lean` (four verified theorems and the
`nativeNames` construction): actual intrinsic two-string Code
`formedV`, `formedV_exact` for every canonical string pair, including
rejecting empty unmarked strings and accepting valid empty raw CNF
where appropriate. Its existential width is uniquely tied to marked
assignment length; actual recursion runs exactly formula length.
The constructed `nativeNames : NativeNames` is completely explicit
and satisfies exact formed valid, verifier, YES and NO terminal
predicate semantics. Existing literal_two_sided can now specialize
to concrete nativeNames; no abstract predicate-name premise remains.
Total new checked theorem declarations: 24, plus checked nativeNames
definition. Remaining source-model closure assumptions above are
not discharged. No claim of full manuscript or P≠NP-only proof.
08425e59c63805cc8f0d20e953f538ea2d381451f1a6e7b487c6eee65240204f  PaperIIFormedVerifierName.lean
