# G2420 — semantic and arithmetic kernel for sharp IND and Sigma1b PIND

Scope: I3/U2, positive-model upgrade from binary PV to S2^1. This is an
actual proof of the induction and witness-collection mechanism in a
represented numeric model, not a proof of the entire native S2^1 model or
of the independence claims. All five modules are checked with Lean 4.26.0,
using only Lean's standard library. No sorry / custom axiom.

## Checked declarations

* **PIND.lean**: `bits_half`, `prefix_parent`, `Hull.Solver.sign_agreement`,
  `Hull.Strict.holds_iff_raw`, `Hull.strict_PIND`. The model carries actual
  represented numeric sequences, with large-set equality. The raw solver
  interface contains deterministic terminal predicates and represented raw
  valuations, not SAT correctness on all ambient witnesses. A strict
  bounded existential is interpreted via actual represented witnesses;
  signed truth is transported through exact witness lift/project maps.
  If a strict PIND instance fails, choose an adjacent positive-to-negative
  edge on the binary prefix chain from 0 to the counterexample. The
  external choice of its index is sharply bounded by the word length and
  is thus represented by full small-index closure. The two prefixes
  contradict the assumed induction step.
* **Collection.lean**: concrete base-B pack, with
  `append_bound`, `append_digit_last`, `append_digit_old`, `pack_extend`,
  `sharply_bounded_collection`, `pack_rows_equiv`. A partial pack has
  exactly min(|x|, |t|) covered rows. The strict formula at x checks the
  pack bound and each actual row; halving shortens the count by one unless
  the cap is already reached. Appending a single represented row witness
  gives the step. PIND establishes the whole pack. No pre-existing choice
  list or collection scheme is assumed.
* **Sharp.lean**: typed sharp bounded syntax, actual internal quantifiers,
  `Sharp.coord` and `Sharp.check_correct` by grammar induction; concrete
  finite fuel bisection `bisect_correct` and `sharp_ordinary_IND`. The
  latter needs only closure under the explicit binary bisection program.
  On a failed ordinary IND instance a true left endpoint and false right
  endpoint give an adjacent crossing in at most |t| bisection iterations.
* **Normalize.lean**: one external exclusive witness bound and actual fixed
  Boolean matrix; `Normal.ofSharp_correct`, `Normal.and_correct`,
  `Normal.or_correct`, `Normal.exists_correct`, `Normal.all_correct`.
  The last uses the proven collection result. Conjunction encodes a pair
  by a+B*b; disjunction uses a tagged interval; numerical bounded
  existential packages the quantified value and its child witness. Sharp
  universal uses an explicit radix pack of all child witnesses. Common
  majorants are paid polynomial-bit numerical terms, not unrestricted
  exponentiation.
* **Sigma.lean**: `Sigma.normalize_correct` by recursion on positive Sigma
  grammar (sharp formulas, conjunction, disjunction, general bounded
  existential, inclusive sharply bounded universal). Inclusive length
  bound is handled by |2*t+1|=|t|+1; `Sigma.full_PIND` proves logical PIND
  of each grammar tree extending strict PIND through the explicit
  normalization and collection proof.

## Interface boundary and archival mapping

The archived `BinaryPVFOL.lean` defines formed-function `Structure`,
typed `Form`, and actual `Holds`. `PaperIIBinarySharpSAT1071.lean`
defines `Sharp : BForm n → Prop` by openF, not, and, or, imp, someLen,
allLen, and `SharpExtra` as closure of `ordinaryIND q`.
`PaperIIBinarySourceSharp1071.lean` proves `source_sharp_IND` via
`sharp_surjective` and `sharp_ordinary` in the earlier BClosed source
hull. That exact model has `BRep U g` over countable unary routines, not
the enlarged BRCP arbitrary-advice hull. The new semantic analogue in
Sharp.lean is not asserted to be definitionally that earlier model.

Remaining exact native adapter obligations:
1. Instantiate Hull.Large and Hull.rep from actual BRCP batch coordinate
   construction with representable total terminal answers, raw Val and
   full small-index closure. Interpret ordinary formed codes, prove the
   coordinate equality quotient, verify ordinary binary PV axioms and
   true universal (or inherited sharp) axioms on that quotient.
2. Produce actual formed FP code for all Term operations, explicit paid
   pack arithmetic, sharp checks and fixed binary bisection. A fixed
   checker is ordinary polynomial time on the relevant paid input
   lengths, but this file does not establish its native one-tape
   compilation.
3. Produce formed Cook raw query and both exact witness maps for every
   fixed generated strict checker (including partial pack). These are
   the nonlogical per-formula assumptions in Strict and Sigma.compiled,
   not PIND or witness collection assumptions. Verify numerical
   majorants are formed polynomial-bit terms for arbitrary native syntax.
4. Transfer the native BForm/Sigma1b grammar and its logical
   satisfaction into the grammar and normal checks here, including
   rewrites of implications/negations into the positive Sigma grammar,
   and transfer `Sigma.full_PIND` and `sharp_ordinary_IND` back to actual
   source proof axioms. Then native derivability soundness gives the I3/U2
   positive model if the other batch and wrong-sign countermodel
   hypotheses are established. This final native syntax-to-model
   adapter and application have not been checked here.

## Replay

In this directory set LEAN_PATH=. and run Lean 4.26.0 in the sequence
PIND, Collection, Sharp, Normalize, Sigma with -o Name.olean.
40 theorem declarations compile. Logs record 22 printed key theorem axiom audits; every dependency is an
ordinary Lean foundation (propext, Classical.choice, Quot.sound),
or fewer, never sorryAx. No archive module was modified.
