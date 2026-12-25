# Exact standard canonical model, TV0 via MCVP, two-sided PowerSentence independence

This adds actual kernel-checked constructions in Lean 4.26.0 and pinned
official Mathlib 4.26.0 to the original project. `StandardV0.lean` contains 11
theorems, `MonotoneTV0.lean` 13. No custom axioms or unproved Lean constants.
The individual modules completed compilation successfully. Reproduce and audit
all declarations with `verify_tv0.sh --audit` after the separate pinned setup.

## Actual standard model and exact V0 independence

- `stdCanonical` uses ordinary Nat and genuinely canonical finite lists
  (empty or ending in true). All its operations and membership are explicit.
  Its injection into the raw standard model is a genuine InitialEmbedding.
- Verified all literal CN B1–B12, L1, L2 and SE. Standard comprehension uses the
  earlier checked raw finite-list constructor, then trims and transfers via
  the proved bounded absoluteness, returning an actual canonical string of
  length at most the bound. `std_satisfies_V0` proves satisfaction of the
  actual full V0 axiom predicate using V0Syntax and proof calculus.
- `canonical_standard_power_sentence` proves the same closed PowerSentence
  introduced in PowerCutProof true in this genuine canonical standard model
  for all valuation environments. The matrix is exactly the earlier
  bounded row existence/continuation assertion, not a replaced formulation.
- `power_sentence_neg_unprovable` uses actual checked proof soundness
  with the canonical standard model and exact positive statement truth,
  not a metatheoretic soundness premise. Together with the previous
  nonstandard cut countermodel, `PowerSentence_independent` proves both
  the sentence and its negation unprovable in the specified literal V0
  theory/ND calculus.

## Literal CN monotone circuit value axiom and actual models of TV0

Primary source Cook–Nguyen, *Logical Foundations of Proof Complexity* author
draft, §8.2.3, Def.8.43 Eq.(8.15) and Thm.8.44, printed pp.189–190
([institutional PDF](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=199)).
The exact pairing/tupling is Example5.44 Eq.(5.21), printed p.101
([source](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=111)).
CN's metatheorem identifies the old-language extension V0+MCVP with TV0.
We have not re-proved that published equivalence or ND/LK system equivalence in
Lean; we do use its actual axiom in the checked model/proof calculus.

- `pairN` and `pairT` are the CN pairing (a+b)(a+b+1)+2b and its literal
  old-language term (2b written b+b); triples are left-associated pairs,
  as in CN. Proofs of monotonicity, band, injectivity and term interpretation.
- `mcvpMatrix` is the exact displayed CN bounded matrix, with free number
  parameters g=0,d=1 and string parameters Y=0,E=1,G=2,I=3.
  It uses arbitrary fan-in AND/OR semantics, initial input row, and linked
  consecutive layers. As in the displayed formula, initial-row checking is
  inside both quantifiers, so d=0 has vacuous check; genuine witnesses still
  have the proper initial row. CN's data convention |I|≤g is not needed:
  the proved statement even permits arbitrary I (only indices x<g are used).
- Actual standard evaluation is `gateValue`, recursive by layer number on
  genuine ordinary Nat. The checker output is a canonical trimmed List.ofFn
  table indexed by the exact paired (z,x) coordinates, with literal old-term
  bound pair(d,g)+1. Pair injectivity makes every represented value agree
  with the computed gate; empty predecessor sets use the logical AND/OR
  identity. The construction has no assumption of circuit solvability.
- `standard_total` verifies the entire literal bounded matrix under all
  standard parameter valuations; `cut_total` applies actual checked
  coordinate witness transfer to obtain it in the actual canonical cut.
- `MCVP` binds the output string via .someS; free parameters are universal
  through the same checked theory satisfaction semantics as V0. `TV0Axiom`
  is exactly the union of existing V0 axiom predicate and that literal MCVP.
  `std_satisfies_TV0` and `cut_satisfies_TV0` prove both actual models
  satisfy it with no opaque model-theory axiom.
- `PowerSentence_TV0_independent` now proves both directions of exact
  PowerSentence independence in that checked extension's ND calculus.
  The positive statement has no witnesses in the nonstandard cut; the
  negated statement is refuted in the standard model. The two model
  constructions and proof soundness are previously verified imports.

## Scope

These are genuine model and proof-calculus results for the exact old-language
power existence sentence and the paper's base theories, not a proof of its
actual SAT, POW2/grammar, DFA or tensor-geometric independence formulations
yet. The power sentence has superpolynomial witness size for the selected
inputs, so it is not an FP-polynomial bounded-output total search statement.
MCVP has polynomial output, so it is retained in this cut. The manuscript's
restricted term-hull endpoint separation still needs actual circuit
omission or specialized code/grammar constraints. No claim about all
formulations of exponentiation, literal ordinary P≠NP, or the entire hierarchy.
