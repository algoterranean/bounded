# L2421: IO-US ambient soundness and strict existential transfer (I4/U3 support)

The three checked theorems in IOUSAmbient.lean prove the finite-exception
argument and the same-filter existential transfer, and the strict bounded witness projection. They use the actual logical
shape of IO-US: apply it to a represented formula masked by a fixed accepted
receipt gate; infinitely many ambient witnesses would yield one fixed finder
contradicting the global eventual receipt/finder incompatibility. Thus for each
fixed gate, the remaining accepted region is genuinely unsatisfiable, not merely
missing a represented witness. Coverage by two fixed positive/negative candidate
routines plus a proper ultrafilter containing tails then gives exact ambient
existence agreement. The transfer and projection theorems are axiom-free; the finite-exception theorem uses standard
Lean logical axioms only. Direct Lean 4.26.0 checks are recorded in
lean-standalone.log.

IOUSNative.lean is the proposed exact archive-native instantiation:
* canonical_tail_unsat: uses the exact mask_FP, masked_H, nativePred_rep,
  canonical_neg_sound, and uniform_eventual_compatibility to get ambient UNSAT
  on every sufficiently late accepted canonical gate for a fixed
  source/certificate pair.
* source_ambient_agreement: transfers native indexed LCC coverage on the
  actual sourceLarge U to the same native represented SAT hull, including
  arbitrary U-equivalent represented inputs (malformed coordinate formulas
  are allowed). No premise of final model agreement.
* literal_of_canonical: preserves the same U while weakening to the
  literal physical checker used by the controller; uses direct uniform
  eventual compatibility for all raw keys rather than assuming literal
  compatibility from canonical compatibility.
* candidate_model_ambient / actual_ious_model_ambient: builds the
  existing physical controller and old V0 model with the retained U and
  exact ambient satisfaction agreement. No assertion that a receipt is a
  standard UNSAT proof without IO-US.

IOUSStrictCook.lean gives the precise formed binary formula transfer
interface StrictCook and theorem strict_coord_of_cook, reusing
BForm, some_sem, open_coord_std, value_coord, and represented
binary quotient witnesses. The Cook predicate is a native raw formula name,
with standard witness completeness and a represented witness decoder. The
remaining obligation is an actual ordinary fixed-program native Cook compiler
for each bounded matrix (and, under NP=coNP, external complement-verifier
selection and its Cook compiler), with both completeness and decoder verified.
The archive does not yet supply a general end-to-end implementation of this
compiler. The assumption is not the target model agreement; it concerns only
actual represented word generation and witnessed native verification.

The two archive-native modules are **unreplayed source drafts**. The attempted
Lean replay stops at missing archive-import oleans (logs retained), before
elaboration of their declarations. They cannot yet be counted as formally
verified. This work does not establish full I4/U3 or seven-result completion.
No archive edits, commits or pushes were made.
