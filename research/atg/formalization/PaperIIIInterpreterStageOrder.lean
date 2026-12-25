import PaperIIINativeFixedFamilyReverse
import PaperIIIInterpreterEndpoint

namespace ATGPaperIIIInterpreterStageOrder
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule

/-- Exact old-language pure guards are monotone at rational scales in
    every bare V0 model, not only standard numerical coordinates. -/
theorem literal_guard_order (M : Model) (HV : Satisfies M V0.Axiom) (p d q e : Nat)
    (hd : 0<d) (hcross : p*e≤q*d) (n : NEnv M) (s : SEnv M) :
    Eval M n s (pureGuard cnExp p d) → Eval M n s (pureGuard cnExp q e) := by
  intro H
  let L:=cn_graphLaws M HV s
  exact (pureGuard_iff_guardPred M HV cnExp cnExp_scoped n s L q e).mpr
    (guardPred_monotone M HV p d q e hd hcross n
      ((pureGuard_iff_guardPred M HV cnExp cnExp_scoped n s L p d).mp H))

/-- The single actual interpreter grants are monotone under genuine
    rational resource containment. -/
theorem B_grant_order (M : Model) (HV : Satisfies M V0.Axiom) (p d q e : Nat)
    (hd : 0<d) (hcross : p*e≤q*d)
    (H : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant q e)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p d) := by
  intro n s hg
  exact H n s (literal_guard_order M HV p d q e hd hcross n s hg)

/-- Whole-model order of the original bare one-interpreter theory stages. -/
theorem B_stage_order (M : Model) (p d q e : Nat) (hd : 0<d) (hcross : p*e≤q*d)
    (H : Satisfies M (interpreterStage q e)) : Satisfies M (interpreterStage p d) := by
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  intro z hz n s
  rcases hz with hv|rfl
  · exact HV z hv n s
  · exact B_grant_order M HV p d q e hd hcross (H _ (Or.inr rfl)) n s

end ATGPaperIIIInterpreterStageOrder
#print axioms ATGPaperIIIInterpreterStageOrder.literal_guard_order
#print axioms ATGPaperIIIInterpreterStageOrder.B_grant_order
#print axioms ATGPaperIIIInterpreterStageOrder.B_stage_order
