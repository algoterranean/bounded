import DynamicSelector

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMEnum PCMKernelClosure PCMRecordCompose PCMRecordFields PCMRecordLocal
open PaperI.Native ConePack
set_option maxHeartbeats 500000

def checkerInput : Word→Word := packFields [nth 0,nth 2,nth 3]
theorem checkerInput_rep : WRep checkerInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h <;> rw [h] <;> exact nth_rep _

theorem checkerInput_exact (m : Nat) (F G H : Word) :
    checkerInput (input m F G H)=dataInput m G H := by
  unfold checkerInput packFields dataInput
  obtain ⟨h0,_,h2,h3⟩:=inputFields m F G H
  simp only [List.map_cons,List.map_nil,h0,h2,h3]

def validInput (f : Word→Bool) (w : Word) : Bool :=
  NativePack2462.packValid (nth 3 w) && f (checkerInput w)

theorem validInput_rep (f : Word→Bool) (hf : BRep f) : BRep (validInput f) :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp _ _ NativePack2462.packValid_rep (nth_rep 3))
    (PCMBooleanComp.boolComp _ _ hf checkerInput_rep)

def stageData (r : Routine) (m : Nat) (F G H : Word) : Option BatchModel.Row :=
  match packDecode H with
  | none => none
  | some p=>acceptedMatch (nativeChecker r) m F (rosterOf G,p)

def output (f : Word→Bool) (w : Word) : Word :=
  if validInput f w then selected w else []

theorem output_rep (f : Word→Bool) (hf : BRep f) : WRep (output f) :=
  PCMConditionalWord.gate_rep _ _ (validInput_rep f hf) selected_rep

theorem output_exact (r : Routine) (f : Word→Bool)
    (he : ∀ m a b, f (encode [sourceSeed m,a,b]) =
      checkPack (nativeChecker r) m (rosterOf a) (packOf b))
    (m : Nat) (F G H : Word) :
    output f (input m F G H)=((stageData r m F G H).map rowEncode).getD [] := by
  unfold output validInput
  rw [(inputFields m F G H).2.2.2,checkerInput_exact]
  change (if NativePack2462.packValid H && f (encode [sourceSeed m,G,H]) then
    selected (input m F G H) else [])=_
  rw [he,selected_exact]
  unfold stageData
  cases hp:packDecode H with
  | none =>
    have h : NativePack2462.packValid H=false := by
      apply Bool.eq_false_of_not_eq_true
      rw [actual_packValid_exact,hp]
      simp
    simp [h]
  | some p =>
    have h : NativePack2462.packValid H=true := by rw [actual_packValid_exact,hp];rfl
    simp only [h,Bool.true_and,packOf,hp,Option.getD_some,acceptedMatch]
    split <;> rfl

theorem actual_dynamic_output (r : Routine) :
    ∃ f : Word→Word, WRep f ∧
      ∀ m F G H, f (input m F G H)=((stageData r m F G H).map rowEncode).getD [] := by
  obtain ⟨f,hf,he⟩:=actualDataCompiler r
  exact ⟨output f,output_rep f hf,output_exact r f he⟩

theorem stageData_guardStage (r : Routine) (m : Nat) (F : Word) (ij : Nat×Nat) :
    stageData r m (mark F)
      (PCMClocked.searchValue (routineAt ij.1) (sourceSeed m))
      (PCMClocked.searchValue (routineAt ij.2) (sourceSeed m)) =
      match produced ij.2 m with
      | none => none
      | some p => acceptedMatch (nativeChecker r) m (mark F)
        (BatchRuntime2449.legalGenerator ij.1 m,p) := rfl

#print axioms checkerInput_rep
#print axioms validInput_rep
#print axioms output_rep
#print axioms output_exact
#print axioms actual_dynamic_output
#print axioms stageData_guardStage
end ATG.PaperII.BatchDynamic2468
