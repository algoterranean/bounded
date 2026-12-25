import PaperIIIInterpreterValueCompletion
import PaperIIIInterpreterHeadRun
import PaperIIIInterpreterStreamTrace

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIIInterpreterGrant ATG.GuardedResourcePrograms

/-- Actual full MCVP witness from the actual checked manuscript B
    stream at any sufficient host size. All command state and head
    trajectories, gate folds and layer checkpoints have been derived from
    the bounded literal checker on the one actual supplied W. -/
theorem actual_mcvp_from_stream (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) :
    ∃ Y,MCVPView M g d E G I Y := by
  exact actual_mcvp_of_heads M HV g d x I G E X F C W H hx
    (fun u hu=>actual_head_load M HV g d x I G E X F C W H hx u hu)
    (fun z a u hz ha hu=>actual_head_read M HV g d x I G E X F C W H hx z a u hz ha hu)
    (fun z a hz ha=>actual_head_put M HV g d x I G E X F C W H hx z a hz ha)

/-- The genuine full-scale B_1 grant over bare V0 entails the original
    literal Cook–Nguyen MCVP axiom, in every model and at every numeric and
    string assignment. No general semantic adequacy hypothesis or fake
    circuit value witness is used. -/
theorem B1_implies_MCVP (M : Model) (HV : Satisfies M V0.Axiom)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant 1 1)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s MCVP := by
  intro n s
  let BF:=basic_facts M HV s
  let g:=n 0
  let d:=n 1
  let r:=streamBlocks M g d
  obtain ⟨X,F,C,W,H⟩:=B1_stream_trace M HV hB g d (s 2) (s 1) (s 0)
  obtain ⟨Y,hY⟩:=actual_mcvp_from_stream M HV g d (suc M r) (s 2) (s 1) (s 0) X F C W H
    (le_suc BF r r (le_refl BF _))
  exact ⟨Y,(mcvpView_exact M n (push Y s)).mpr hY⟩

/-- Literal pure interpreter stage, exactly bare V0 and one B grant. -/
def interpreterStage (p d : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ z=BGrant p d

theorem B1_models_implies_TV0 (M : Model) (H : Satisfies M (interpreterStage 1 1)) :
    Satisfies M TV0Axiom := by
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  have hB := H (BGrant 1 1) (Or.inr rfl)
  intro z hz n s
  rcases hz with hv|rfl
  · exact HV z hv n s
  · exact B1_implies_MCVP M HV hB n s

theorem TV0_models_interpreterStage (M : Model) (H : Satisfies M TV0Axiom) (p d : Nat) :
    Satisfies M (interpreterStage p d) := by
  intro z hz n s
  rcases hz with hv|rfl
  · exact H z (Or.inl hv) n s
  · exact TV0_BGrant M H p d n s

/-- Exact manuscript full-scale endpoint at the level of actual model
    classes. Both directions are machine checked, not an assumed theorem
    transfer through an external completeness metatheorem. -/
theorem B1_models_iff_TV0 (M : Model) : Satisfies M (interpreterStage 1 1) ↔ Satisfies M TV0Axiom :=
  ⟨B1_models_implies_TV0 M,fun H=>TV0_models_interpreterStage M H 1 1⟩

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.actual_mcvp_from_stream
#print axioms ATGPaperIIIInterpreterSchedule.B1_implies_MCVP
#print axioms ATGPaperIIIInterpreterSchedule.B1_models_implies_TV0
#print axioms ATGPaperIIIInterpreterSchedule.TV0_models_interpreterStage
#print axioms ATGPaperIIIInterpreterSchedule.B1_models_iff_TV0
