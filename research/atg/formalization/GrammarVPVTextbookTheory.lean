import GrammarVPVLiteralBase

/-! Literal Cook--Nguyen VPV defining axiom families over intrinsic
formed codes, and the exact printed LK2 rule nonproof theorem. -/
namespace ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVLiteralAxioms ATG.GrammarVPVLiteralBase
open ATG.GrammarVPVUniversalSourceLK ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVTextbookLK2
open ATG.GrammarVPVProofSemantics
noncomputable section

/-- CN Def. 8.2 exact universal source axiom schema; all operation
parameters are intrinsic finite formation codes. (5.37),(5.38),
(8.1),(8.2) use their literal source base bounds. -/
inductive Axiom : LiteralAxiom→Prop where
  | basic (p : CMatrix 4 ATG.GrammarVPVLiteralBase.Ctx) (hp : p∈literalBasic) : Axiom ⟨4,ATG.GrammarVPVLiteralBase.Ctx,p⟩
  | comprehension {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
      Axiom ⟨k+1,prepend arg,L537 p t⟩
  | minimization {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
      Axiom ⟨k+1,prepend arg,L538 p t⟩
  | recBase {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
      (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
      Axiom ⟨k+1,prepend arg,L81 g h t⟩
  | recStep {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
      (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
      Axiom ⟨k+1,prepend arg,L82 g h t⟩

def LiteralVPV : Set LiteralAxiom := {a | Axiom a}

theorem literal_axiom_std (a : LiteralAxiom) (h : Axiom a) (x : Env a.ctx) :
    satisfies x (realizeMatrix a.matrix) := by
  cases h with
  | basic p hp=>exact literalBasic_std p hp x
  | comprehension p t=>exact L537_std p t x
  | minimization p t=>exact L538_std p t x
  | recBase g h t=>exact L81_std g h t x
  | recStep g h t=>exact L82_std g h t x

theorem literal_source_true : SourceTrue LiteralVPV := literal_axiom_std
theorem literal_std : Models Std (Image LiteralVPV) := image_std _ literal_source_true
theorem literal_cut : Models Cut (Image LiteralVPV) := image_cut _ literal_source_true

/-- Paper I N_term: actual literal VPV source axiom family and the
printed CN LK2 structural/connective/quantifier/equality rules.
Both syntactic proof directions fail, with no naming, proof soundness,
or axiom-realization premise. -/
theorem textbook_VPV_independent :
    ¬GrammarVPVTextbookLK2.Provable LiteralVPV textbookNterm ∧
      ¬GrammarVPVTextbookLK2.Provable LiteralVPV (.neg textbookNterm) :=
  textbook_independent _ literal_source_true

#print axioms literal_axiom_std
#print axioms literal_source_true
#print axioms literal_std
#print axioms literal_cut
#print axioms textbook_VPV_independent
end
end ATG.GrammarVPVTextbookTheory
