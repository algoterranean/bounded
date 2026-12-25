import PaperIISourceBoolCheck
import PaperIIPCMCanonicalLaneSource
import PaperIISourceLCC

/-! The actual fixed-lane negative checker family. A single native
polynomially stopped Boolean-output search source is chosen for each
standard lane. Its coordinate specialization is an explicit state
product and physical cleanup, followed by the genuine Boolean row.
The choice of a source for each standard lane is not a uniform
variable-index code-generation theorem. -/
namespace ATG.PaperII.PCMCanonicalNegativeFamily
open PaperI.Native PCMKernelClosure PCMCanonicalLaneSource
open SourceModel SourceNativeClosure SourceBoolCheck SourceLCC
open DynamicStages SourceStageAdequacy SourceMarkerClosure
abbrev Bits:=PaperI.Native.Bits

def family (R:SourceModel.Routine):NegativeFamily where
  negativeCode:=code R
  legal:=code_legal R
  report:=fun x _ T=>SourceBoolCheck.report R x T
  stable:=by
    intro x F T S
    refine ⟨rfl,rfl,rfl,?_⟩
    rw [verdict R x T,verdict R x S]
  coeff:=4*R.coeff+8
  degree:=R.degree

theorem family_ready (R:SourceModel.Routine) (x F:Bits) (T:Nat)
    (h:((family R).report x F T).ticks≤T):
    checkReady ((family R).negativeCode x) F T ((family R).report x F T):=
  SourceBoolCheck.ready R x F T h

theorem family_time (R:SourceModel.Routine) (x F:Bits) (T:Nat):
    ((family R).report x F T).ticks≤(family R).coeff*(x.length+2)^(family R).degree := by
  have hf:= (firstTime_spec R x).1
  change firstTime R x≤R.coeff*(x.length+2)^R.degree at hf
  have hL:1≤(x.length+2)^R.degree:=Nat.pow_pos (by omega)
  change 4*firstTime R x+8≤(4*R.coeff+8)*(x.length+2)^R.degree
  rw [Nat.add_mul,Nat.mul_assoc]
  have hp:=Nat.mul_le_mul_left 4 hf
  have hc:=Nat.mul_le_mul_left 8 hL
  omega

theorem boolean_source (r:Nat) (G A:SourceModel.Routine):
    ∃ R:SourceModel.Routine,∀ x:Bits,value R x=[nativePred r G A x] :=
  wrep_has_routine _ (PCMNativeComplete.nativeKernels.boolWord _ (nativePred_rep r G A))

noncomputable def laneSource (r:Nat) (G A:SourceModel.Routine):SourceModel.Routine:=
  Classical.choose (boolean_source r G A)

theorem laneSource_value (r:Nat) (G A:SourceModel.Routine) (x:Bits):
    value (laneSource r G A) x=[nativePred r G A x] :=
  Classical.choose_spec (boolean_source r G A) x

noncomputable def laneFamily (r:Nat) (G A:SourceModel.Routine):NegativeFamily :=
  family (laneSource r G A)

theorem lane_verdict (r:Nat) (G A:SourceModel.Routine) (x F:Bits) (T:Nat):
    checkOK ((laneFamily r G A).negativeCode x) ((laneFamily r G A).report x F T) ↔
      nativePred r G A x=true := by
  change checkOK (code (laneSource r G A) x) (SourceBoolCheck.report (laneSource r G A) x T) ↔ _
  rw [verdict,laneSource_value,observe_single]

theorem lane_ready (r:Nat) (G A:SourceModel.Routine) (x F:Bits) (T:Nat)
    (h:((laneFamily r G A).report x F T).ticks≤T):
    checkReady ((laneFamily r G A).negativeCode x) F T ((laneFamily r G A).report x F T) :=
  family_ready _ _ _ _ h

theorem lane_time (r:Nat) (G A:SourceModel.Routine) (x F:Bits) (T:Nat):
    ((laneFamily r G A).report x F T).ticks≤
      (laneFamily r G A).coeff*(x.length+2)^(laneFamily r G A).degree :=
  family_time _ _ _ _

#print axioms family
#print axioms family_ready
#print axioms family_time
#print axioms boolean_source
#print axioms laneSource_value
#print axioms lane_verdict
#print axioms lane_ready
#print axioms lane_time
end ATG.PaperII.PCMCanonicalNegativeFamily
