import NegativeRows2457
import StageSigned2457
import ActualResidual2461
namespace ATG.PaperII.FixedPack2457
open ATG.AdviceNative2431 (represented SR)
open BatchPhysical2451 (guardStage LegalQuery rawOf)
open BatchRuntime2443 (produced concretePack)
open BatchModel (Raw negativeRaws)
open PCMEnum (Routine)
open ATG.C2438 (markNum)
open Filter
noncomputable section
theorem fixed_stage_negative_roster (r:Routine)(U:Ultrafilter Nat)(F:SR U)(i j:Nat)
    (hlegal:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m)
    (hs:∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row):
    represented U (fun m=>markNum (ConePack.encode (negativeRaws (concretePack j m)))):=by
  apply ATG.AdviceNative2431.represented_equiv U (field_marked_rep U F.val F.property _ (negativeWord_rep j))
  apply ((legal_mark U F hlegal).and hs).mono
  intro m ⟨he,row,ht⟩
  unfold guardStage at ht
  cases hp:produced j m with
  | none=>simp [hp] at ht
  | some p=>
    rw [he,negativeWord_exact _ _ _ _ hp,concretePack,hp]
    rfl
theorem fixed_stage_residual (r:Routine)(U:Ultrafilter Nat)(F:SR U)(i j:Nat)
    (hlegal:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m)
    (hs:∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row):
    represented U (fun m=>markNum (BatchModel.residual (negativeRaws (concretePack j m)))):=by
  obtain ⟨f,hf,he⟩:=RawGuard2461.residual_native_legal
  have hrep:=PCMWordCompFull.wordComp f (negativeWord j) hf (negativeWord_rep j)
  apply ATG.AdviceNative2431.represented_equiv U (field_marked_rep U F.val F.property _ hrep)
  apply ((legal_mark U F hlegal).and hs).mono
  intro m ⟨hm,row,ht⟩
  have hpack:=(BatchNativeConflict2449.guarded_stage_sound r m (rawOf (F.val m)) (i,j) row ht).1
  have hrows:∀ w∈negativeRaws (concretePack j m),(RawParser.parse w).isSome=true:=by
    intro w hw
    obtain ⟨s,sh,rfl⟩:=List.mem_map.mp hw
    exact hpack.2.1 s (List.mem_filter.mp sh).1
  unfold guardStage at ht
  cases hp:produced j m with
  | none=>simp [hp] at ht
  | some p=>
    rw [hm]
    change markNum (BatchModel.residual (negativeRaws (concretePack j m))) =
      markNum (f (negativeWord j (input m (PaperI.Native.mark (rawOf (F.val m))))))
    rw [negativeWord_exact _ _ _ _ hp]
    have hq:concretePack j m=p:=by simp [concretePack,hp]
    rw [←hq,he _ hrows]

/-- All fixed-stage truth except the genuine selector witness lift. -/
def LiftFields (r:Routine)(U:Ultrafilter Nat):Prop:=
  ∀ F:SR U,∀ i j,
    (∀ᶠ m in (U:Filter Nat),LegalQuery F.val m) →
    (∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row) →
    ∀ W:SR U,
      (∀ᶠ m in (U:Filter Nat),BatchModel.val (F.val m).bits (W.val m).bits=true) →
      (∀ᶠ m in (U:Filter Nat),(BatchNativeConflict2449.pickedRow r (fun m=>rawOf (F.val m)) i j m).bit=false) →
      represented U (fun m=>markNum (BatchModel.liftPack (concretePack j m)
      (BatchNativeConflict2449.pickedRow r (fun m=>rawOf (F.val m)) i j m).raw (W.val m).bits))

theorem signed_truth_of_lifts (r:Routine)(U:Ultrafilter Nat)
    (uu:BatchModel.Unbounded (PCMFiniteModel.asLarge U))
    (safe:BatchModel.GlobalSafety (BatchRuntime2443.nativeChecker r) PCMClockedChecker.H)
    (lifts:LiftFields r U):BatchPhysical2451.FixedStageTruth r U:=
  signed_truth_of_residual_lifts r U uu safe (fun F i j hlegal hs=>
    ⟨fixed_stage_residual r U F i j hlegal hs,lifts F i j hlegal hs⟩)

#print axioms signed_truth_of_lifts
#print axioms fixed_stage_residual
#print axioms fixed_stage_negative_roster
end
end ATG.PaperII.FixedPack2457
