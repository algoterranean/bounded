import NativeMask2449
import PhysicalLoop

namespace ATG.PaperII.BatchNativeConflict2449
open BatchRuntime2443 (nativeChecker concretePack produced defaultRow)
open BatchRuntime2449 (legalGenerator)
open BatchPhysical2451 (guardStage guardedRuntime schedule Pair)
open BatchModel (Raw Row Pack ValidPack Recipe PackClosure Rep HullSAT Unbounded GlobalSafety)
open PCMEnum (Routine)
open PaperI.Native (mark)

theorem guarded_stage_sound (r : Routine) (m : Nat) (F : Raw) (ij : Pair) (row : Row)
    (h : guardStage r m F ij = some row) :
    ValidPack (nativeChecker r) m (legalGenerator ij.1 m) (concretePack ij.2 m) ∧
      row ∈ (concretePack ij.2 m).rows ∧ row.raw = mark F := by
  unfold guardStage at h
  cases hp : produced ij.2 m with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    unfold BatchModel.acceptedMatch at h
    split at h
    · rename_i hc
      exact ⟨by simpa [concretePack,hp] using (BatchModel.checkPack_exact _ _ _ _).mp hc,
        by simpa [concretePack,hp] using List.mem_of_find?_eq_some h,
        by simpa using List.find?_some h⟩
    · contradiction

theorem guarded_runtime_sound (r : Routine) (m : Nat) (F : Raw) (ps : List Pair)
    (ij : Pair) (row : Row) (h : guardedRuntime r m F ps = some (ij,row)) :
    ij ∈ ps ∧ guardStage r m F ij = some row := by
  induction ps with
  | nil => simp [guardedRuntime] at h
  | cons p ps ih =>
    cases hs : guardStage r m F p with
    | none =>
      have hh := ih (by simpa [guardedRuntime,hs] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩
    | some a =>
      have he : p=ij ∧ a=row := by simpa [guardedRuntime,hs] using h
      exact ⟨by simp [he.1],by simpa [he.1,he.2] using hs⟩

def pickedRow (r : Routine) (F : Nat → Raw) (k l m : Nat) : Row :=
  (guardStage r m (F m) (k,l)).getD defaultRow

theorem guarded_runtime_verdict (r : Routine) (U : Large Nat) (uu : Unbounded U)
    (recipes : Nat → Recipe Raw) (safe : GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (coverage : CoversTriples recipes)
    (F : Nat → Raw) (k l : Nat)
    (fields : PackClosure U recipes (concretePack l) (pickedRow r F k l))
    (hs : U.mem (fun m=>∃ row, guardedRuntime r m (F m) (schedule m)=some ((k,l),row))) :
    (HullSAT U recipes (fun m=>mark (F m)) ↔
      U.mem (fun m=>(pickedRow r F k l m).bit=true)) ∧
    U.mem (fun m=>∃ row, guardedRuntime r m (F m) (schedule m)=some ((k,l),row) ∧
      row=pickedRow r F k l m) := by
  have hm : U.mem (fun m=>∃ row, guardedRuntime r m (F m) (schedule m)=some ((k,l),row) ∧
      guardStage r m (F m) (k,l)=some row) := U.mono
    (fun m ⟨row,hr⟩=>⟨row,hr,(guarded_runtime_sound _ _ _ _ _ _ hr).2⟩) hs
  have hp : U.mem (fun m=>ValidPack (nativeChecker r) m (legalGenerator k m) (concretePack l m)) :=
    U.mono (fun m ⟨row,_,ht⟩=>(guarded_stage_sound _ _ _ _ _ ht).1) hm
  have hr : U.mem (fun m=>pickedRow r F k l m∈(concretePack l m).rows) := by
    apply U.mono _ hm
    intro m ⟨row,_,ht⟩
    simpa [pickedRow,ht] using (guarded_stage_sound _ _ _ _ _ ht).2.1
  have he : U.mem (fun m=>(pickedRow r F k l m).raw=mark (F m)) := by
    apply U.mono _ hm
    intro m ⟨row,_,ht⟩
    simpa [pickedRow,ht] using (guarded_stage_sound _ _ _ _ _ ht).2.2
  have hsat : HullSAT U recipes (fun m=>mark (F m)) ↔
      HullSAT U recipes (fun m=>(pickedRow r F k l m).raw) := by
    constructor <;> rintro ⟨W,rW,hW⟩ <;> refine ⟨W,rW,?_⟩
    · exact U.mono (fun m hx=>by simpa only [hx.1] using hx.2) (U.inter he hW)
    · exact U.mono (fun m hx=>by simpa only [←hx.1] using hx.2) (U.inter he hW)
  refine ⟨hsat.trans (native_mask_correct r recipes safe coverage U uu
      (legalGenerator k) (concretePack l) (pickedRow r F k l) fields hp hr),?_⟩
  apply U.mono _ hm
  intro m ⟨row,hr,ht⟩
  exact ⟨row,hr,by simp [pickedRow,ht]⟩

#print axioms guarded_stage_sound
#print axioms guarded_runtime_sound
#print axioms guarded_runtime_verdict
end ATG.PaperII.BatchNativeConflict2449
