import NativeWeakStages2433
import PaperIIIInterpreterAnchoredEndpoints

/-! Checked definitional identity of the slim native anchored predicates
with the archived anchored names. No proof-system translation. -/
namespace PaperI.Seven.ArchivedAnchoredNames2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIInterpreterSchedule
open PaperI.Seven.NativeFixedNegative2433 PaperI.Seven.NativeWeakStages2433

theorem fixed_base_eq_archived (p : Nat) :
  FixedPrimeBase p = anchoredBase p := rfl

theorem fixed_stage_eq_archived (p a d : Nat) :
  AnchoredStage p a d = anchoredStage p a d := rfl

#print axioms fixed_base_eq_archived
#print axioms fixed_stage_eq_archived
end PaperI.Seven.ArchivedAnchoredNames2433
