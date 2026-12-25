# Literal two-sorted proof calculus and actual canonical V0 model

Third pass, Cycle1019, independent audit branch. No existing owner module
or manuscript is modified. Exact official Lean 4.26.0 and isolated Mathlib
v4.26.0 cache; pinned compilation of all three new files and imports
exit zero, no warnings/errors. Every 35 theorem declarations printed
axioms only among propext, Quot.sound, Classical.choice (or none).
No custom axioms or admitted proofs.

## New verified declarations

- **TwoSortedProof.lean (26):** actual NTerm and bounded Formula from
  TwoSortedSemantics, simultaneous substitution of number terms and
  string variable indices, literal renaming through bound indices, explicit
  lifts for both sorts. The proofs of eval_renameTerm, eval_subTerm,
  eval_subBound and holds_subst relate substitution syntax to actual
  valuation semantics, with capture avoidance under both sorts of binder.
  FullFormula adds allN/someN/allS/someS and full propositional syntax
  while embedding the bounded sublanguage. holds_expand verifies its
  bounded-quantifier notation with bounds evaluated outside their own
  binder. holds_weakN/S and holds_instN/S verify eigenvariable context
  shift and actual term substitution.
- The **literal inductive Derives** relation uses syntactic assumptions,
  theory-axiom membership, weakening, classical propositional natural
  deduction, quantifier introduction/elimination for both sorts (shift
  context, not semantic freshness premise), equality reflexivity and
  formula substitutivity, and bounded notation expansion/folding. No rule
  accepts arbitrary semantic entailment as proof. sound is proved by
  induction over derivations for every valuation. theorem_sound,
  countermodel_nonproof and actual_independence use the literal empty-
  context proof relation, not an abstract model-soundness hypothesis.
  derives_mono and derives_finite_support prove directly from syntax
  that every derivation uses a finite list of actual axioms. Consequently
  directed_union_provable proves for increasing sequences of actual
  syntactic axiom sets that every theorem of their union appears at a
  finite stage (the precise proof-theoretic ingredient used by Paper III).
- **V0Syntax.lean (5):** actual 15 formulas B1–B12, L1, L2 and SE;
  old-language arithmetic and string membership/length/equality; bounded
  comprehension schema over actual Formula, binding a fresh output string
  and a fresh number index, shifting old string references. Exact
  semantic equivalence proved in comp_semantics, no assumption of
  comprehension for arbitrary full formulas or unbounded string
  quantification. satisfies_base combines truth of all fifteen matrices
  and bounded comprehension to satisfy the literal V0 axiom set; base_nonproof
  uses actual calculus soundness. Standard schema allows term bounds
  (capture-avoiding instances of the variable-bound form). Source:
  [Nguyen and Cook, The Complexity of Proving the Discrete Jordan Curve
  Theorem, Figure 1 and Section 2.2](https://www.cs.utexas.edu/~tocl/a/438nguyen.pdf#page=6),
  checked primary source.
- **CanonicalV0Proof.lean (4):** imports actual CanonicalStrings model
  and the new axiom/calculus modules. exact_basic_schema is kernel rfl:
  independently transcribed 15 axiom matrices exactly equal those proved
  for the canonical cut. canonicalCut_satisfies_V0 proves actual canonical
  nonstandard cut satisfies the whole literal V0 axiom set, including
  comprehension schema, using source350's actual proofs without assumed
  model facts. canonicalCut_V0_sound and canonicalCut_V0_nonproof give
  direct derivation-truth and falsifying-valuation-to-nonproof for that
  **constructed** model. Source350's separate nonstandard_canonical_cut
  gives an actual element above/unequal to the embedded standard numbers.

## Reproduction and frozen hashes

Compile TwoSortedSemantics.lean, TwoSortedProof.lean and V0Syntax.lean
into a fresh temporary import folder with pinned Lean (LEAN_PATH including
folder); NonstandardArithmetic.lean, NonstandardStrings.lean,
CanonicalStrings.lean then CanonicalV0Proof.lean via pinned Mathlib Lake
environment and same temporary folder. Do not modify root Lake files.

| Source | SHA256 |
| --- | --- |
| TwoSortedProof.lean | cdd59ca88c0c212e9c1d5e17a6cc4206bed262c4080d44c91a90998fea4881e7 |
| V0Syntax.lean | eb2eec7fe146f8247f898c4fe4f39edb0186c1853dca4eeb383c5ae4956e13ff |
| CanonicalV0Proof.lean | ee2e013552fc0662d73191afaf138c6a6d29358e2fa9b6222c1b6fc510af8b09 |

Reports TWO_SORTED_PROOF_AXIOMS.txt, V0_SYNTAX_AXIOMS.txt,
CANONICAL_V0_PROOF_AXIOMS.txt give all 26+5+4 prints.

## Scope boundary

This materially closes the previous semantic-vs-proof-model gap for the
canonical polynomial-length cut and literal V0 language/axiom calculus.
The natural deduction rules are the familiar standard classical
first-order rules with separate sorts and explicit equality substitution.
A mechanically checked equivalence to the particular Cook–Nguyen LK
proof encoding is not yet supplied, nor an executable bit-level proof
checker. In particular the proof calculus theorem is for actual syntax
and derivations here, not a generic replacement for an unverified
external theorem prover. The actual model's axiom satisfaction is not
dependent on that calculus choice. No new independence theorem for
a manuscript-specific target yet: literal target sentence translation,
native certificate semantics and polynomial representation in the model,
and its actual truth/falsity remain to prove. No TV0/PV1 theory axioms or
RSUV translation proved. The non-initial named term-hull mechanism of
Paper I/III needs the separately checked named-selector closure and actual
circuit families, not this arithmetic-initial model.
