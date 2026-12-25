# Paper II — Cycle 1043: actual first-order model and exact sentence

44 new checked theorem declarations (owner track 862 cumulative), plus
one separately audited filter non-bottom instance. All six sources
compiled pinned Lean 4.26.0 / existing pinned Mathlib project, no
placeholders or extra axioms. Axiom outputs only ordinary core
propext, Classical.choice, Quot.sound, as applicable.

| Source | Theorems | Lines | SHA-256 |
|---|---:|---:|---|
| PaperIIFirstOrderHull.lean | 10 | 176 | c9c03a7141118f584d938ba5db1b8ac8d97a7f44b6f43f33c1d7c81e1aa65c91 |
| PaperIIActualTotalModel.lean | 13 | 189 | 6d4af463c299ac421e580955e7cf8657025f6eed929f5f12da0e7a60bbdcd16a |
| PaperIIActualTotalSentence.lean | 5 | 125 | 9d25a9126cd28230b25fef00f9efddebe75b55e6ea6eae523e337a1973bb21dd |
| PaperIIStandardNativeDecision.lean | 6 | 172 | ea20c14f17f1a78165442dfcde97ba910238b4df4d360cbfbad65c784235f96b |
| PaperIIBoundedSearchTransfer.lean | 6 | 112 | 7a4af40b51d428ecb8b8c02bf63f20409b123524bbc769f56e698e286538086e |
| PaperIIRecursiveBoundedMatrix.lean | 4 | 112 | 0dde0b3b82c511f02c098a1e8202c12b42105f607d45e85a54fc3215e06356ac |

## Exact theorem progress toward thm:lcc

- **FirstOrderHull:** realizes the actual previous abstract Large filter
  as a Mathlib Ultrafilter with precisely equal large-set truth. Uses
  standard tagged value universe Nat ⊕ Bits and tagged unary-number/raw
  word representatives (numbers represented by unary word names).
  Constructs an actual Mathlib FirstOrder.Language.Substructure of
  its ultrapower, proof of operation closure from the explicit
  OpClosed interface for the chosen standard operation signature.
  Proves coordinate relation realization, actual source class
  saturation, and true standard universal theory transfer via the
  diagonal elementary embedding and Mathlib's universal-substructure
  theorem. The language includes fixed actual relations; these do not
  add existential witnesses. Treat this as a tagged raw-word expansion,
  not silently the literal two-sorted VPV or binary-number PV1 syntax.
- **ActualTotalModel:** exact native predicates interpreted in actual
  Mathlib structure: raw-word tag, positive unary degree, valid
  encoded decision table, actual SAT witness verifier, and YES/NO
  complete supplied native terminal/clock. Any raw-tag element has
  a represented actual word source function; SAT quantification agrees
  with HullSAT, not ambient SAT. Every actual terminal record from the
  previous coordinate theorem is represented as a model element.
  actual_model_total and source_model_total realize native totality
  for genuinely arbitrary represented model inputs, with the same A,d.
- **ActualTotalSentence:** literal closed Mathlib first-order syntax
  with explicit de Bruijn indices, semantics independently verified
  under unrestricted quantifiers and appropriate sort tags. The
  native YES/NO relation includes the full first-terminal predicate.
  TotalSentence says ∃A,d legal/positive, ∀raw F ∃t,z,w either
  genuine YES and existential verifying word or genuine NO and no
  verifying word. source_hull_sentence realizes both all true
  universal sentences of this operation signature and TotalSentence
  in the SAME actual first-order substructure. Semantic non-entailment
  of its negation proved without proof-system soundness assumptions.
- **StandardNativeDecision:** independent standard side of that SAME
  sentence. NativeClockedSAT literally uses one actual legal native
  finite state machine and fixed positive ordinary integer d,
  bounded first-terminal simulation through (|F|+2)^d on every raw F,
  actual terminal state and standard witness truth.
  first_from_verdict and verdict_from_first prove exact equivalence
  with supplied traces, using actual initial-live proof and common
  true-origin trajectory, constructive finite canonical packing.
  standard_sentence proves Val realizes TotalSentence iff
  NativeClockedSAT. two_actual_models provides two genuine
  first-order models of the SAME true universal theory with opposite
  truth values, conditional on the source/fair/negative/closure
  hypotheses and ¬NativeClockedSAT. No external equivalence with
  P!=NP or standard FP implementation is silently invoked.
- **BoundedSearchTransfer:** actual finite search selector for
  a test over the supplied unary range [0,B], exact selection if
  success exists, always output <=B. If this explicit operation is
  named in the closed standard operation language, bounded numeric
  existential and dual universal coordinate truth agree with
  quantification over represented numeric elements; no arithmetic
  initiality assumed or unrestricted string witness found.
- **RecursiveBoundedMatrix:** arbitrary fixed nested bounded-number
  matrices composed of actual Boolean atoms, negation, conjunction
  and bounded unary existential (universal by dual). Structural
  induction proves represented truth iff coordinate U-large truth
  using only explicit named closure of actual finite search for each
  nested submatrix. This advances native bounded-number checker
  absoluteness, not a claim that all literal native checker syntactic
  formulas have already been translated into this matrix grammar.

## Remaining exact obligations

The actual first-order model construction and exact native terminal
sentence are now checked (instead of just quotient event predicates).
The two-model criterion is conditional. The remaining connection to
the original paper still requires: (i) identify the ordinary fixed FP
operation signature and prove OpClosed for all its operations in
the native source hull, including actual source adequacy and fair
description generation and the explicit CanonicalClosure constructors;
(ii) complete actual dynamic negative checker source representation
and runtime/readiness guarantees; (iii) instantiate the *literal*
canonical two-sorted VPV/TV0 and single-sorted PV1 arithmetic languages
with correct canonical finite-set string and binary/unary numeric
translations, tie the precise native checker bounded formulas to the
recursive bounded matrix semantics and verify the relevant axioms and
proof-calculus interpretation; (iv) prove the ordinary P!=NP
standard-side implication via actual resource-preserving native
simulation (no identification was assumed in NativeClockedSAT).
No unconditional conventional SAT separation or full manuscript
completion claimed. Work in this cycle was mathematical source/model
interpretation; no duplicate runtime verifier implementation.
