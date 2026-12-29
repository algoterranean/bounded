import ArchivedWeakNames2441

/-! Exact archived naming of the full weak family. Both polarities can
be transferred by the same actual definitional equalities. The negative
model is already constructed without external premises. -/
namespace PaperI.Seven.ArchivedWeakFamily2441
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterModularStages
open PaperI.OrdinaryInterpreterTransfer PaperI.HardNative PaperI.OrdinaryVerifier
open PaperI.Seven.NativeOldTruth2425 PaperI.Seven.NativeFixedNegative2433
open PaperI.Seven.NativeBUnion2433 PaperI.Seven.NativeWeakStages2433
open PaperI.Seven.ArchivedAnchoredNames2433 PaperI.Seven.ArchivedWeakNames2441

def ArchivedAllNonproof (p : Nat) (f : FullFormula) : Prop :=
    ¬Provable (anchoredProperUnion p) f ∧
    ¬Provable (OldTruthExtension V0.Axiom) f ∧
    ¬Provable (OldTruthExtension bareProperUnion) f ∧
    (∀ a d, 0<a → a<d → ¬Provable (OldTruthExtension (interpreterStage a d)) f) ∧
    ¬Provable (anchoredBase p) f ∧
    ¬Provable (OldTruthExtension (modAnchor p)) f ∧
    (∀ a d, ¬Provable (OldTruthExtension (modLower p a d)) f ∧
      ¬Provable (OldTruthExtension (FullPrimeLower p a d)) f) ∧
    (∀ a d, 0<a → a<d → ¬Provable (OldTruthExtension (modUpper p a d)) f ∧
      ¬Provable (anchoredStage p a d) f)

theorem archived_family_exact (p : Nat) (f : FullFormula) :
    AllCoveredNonproof p f ↔ ArchivedAllNonproof p f := by
  rfl

theorem archived_family_negative (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula := by
  apply (archived_family_exact p _).mp
  by_cases h:p=2
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact all_covered_negative p 3 (by omega)
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact all_covered_negative p 2 h

#print axioms archived_family_exact
#print axioms archived_family_negative
end PaperI.Seven.ArchivedWeakFamily2441
