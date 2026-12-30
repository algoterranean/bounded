import BoundedHalt2463
import GuardedVerdict2449
import PhysicalCookAdapter2454

/-! Choose a single genuine first successful stage on a large set.
The stage is chosen from the already verified fixed finite prefix,
not from a new countability or selection oracle. -/
namespace ATG.PaperII.BatchPhysical2451
open BatchModel (Raw Row Unbounded)
open BatchRuntime2443 (large_some)
open ATG.PaperII.BatchNativeConflict2449 (guarded_runtime_sound)
open ATG.AdviceNative2431
open PCMEnum (Routine)
open Filter
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1200000

def rawOf (x:Nat):Raw:=x.bits.dropLast

theorem rawOf_mark (x:Nat)(hx:x≠0):mark (rawOf x)=x.bits:=by
  apply ATG.PaperII.FormedStrictCook2454.mark_drop_of_positive
  intro he
  have hd:=ATG.BinaryPVCut.decode_bits x
  rw [he] at hd
  exact hx hd.symm

theorem rawOf_eq (x:Nat)(raw:Raw)(h:x.bits=mark raw):rawOf x=raw:=by
  unfold rawOf
  rw [h]
  simp [mark]

theorem fixed_guarded_stage (r:Routine)(U:Ultrafilter Nat)(hu:Unbounded (PCMFiniteModel.asLarge U))
    (F:Seq)(i j:Nat)
    (hcover:∀ᶠ m in (U:Filter Nat),∃ raw row,
        (F m).bits=mark raw ∧ guardStage r m raw (i,j)=some row):
    ∃ k l,∀ᶠ m in (U:Filter Nat),∃ row,
      guardedRuntime r m (rawOf (F m)) (schedule m)=some ((k,l),row) ∧
      guardStage r m (rawOf (F m)) (k,l)=some row := by
  let pref:=FiniteFairIndices.squarePrefix (max i j+1)
  let V:=PCMFiniteModel.asLarge U
  have htail:∀ᶠ m in (U:Filter Nat),max i j+1≤m:=hu _
  have hfixed:V.mem (fun m=>∃ ij∈pref,∃ row,
      guardedRuntime r m (rawOf (F m)) (schedule m)=some (ij,row) ∧
      guardStage r m (rawOf (F m)) ij=some row):=by
    apply (htail.and hcover).mono
    intro m hm
    obtain ⟨raw,row,he,hs⟩:=hm.2
    have hh:rawOf (F m)=raw:=rawOf_eq _ _ he
    have hmem:(i,j)∈pref:=(FiniteFairIndices.square_mem _ _ _).mpr ⟨by omega,by omega⟩
    obtain ⟨⟨ij,row'⟩,hfirst⟩:=guarded_success r m raw pref (i,j) row hmem hs
    obtain ⟨hin,hguard⟩:=guarded_runtime_sound _ _ _ _ _ _ hfirst
    obtain ⟨tail,ht⟩:=FiniteFairIndices.nested_prefix (max i j+1) m hm.1
    have hp:schedule m=pref++tail:=ht
    refine ⟨ij,hin,row',?_,?_⟩
    · rw [hp,hh]
      exact guarded_prefix_stable _ _ _ _ _ _ hfirst
    · simpa only [hh] using hguard
  obtain ⟨⟨k,l⟩,_,hv⟩:=large_some V pref _ hfixed
  exact ⟨k,l,hv⟩

/-- Both the chosen fixed stage and its verdict bit are U-large.
The finite selection is independent of the physical body contract. -/
theorem fixed_guarded_verdict (r:Routine)(U:Ultrafilter Nat)(hu:Unbounded (PCMFiniteModel.asLarge U))
    (F:Seq)(i j:Nat)
    (hcover:∀ᶠ m in (U:Filter Nat),∃ raw row,
        (F m).bits=mark raw ∧ guardStage r m raw (i,j)=some row):
    ∃ (k l:Nat) (v:Bool),∀ᶠ m in (U:Filter Nat),∃ row,
      guardedRuntime r m (rawOf (F m)) (schedule m)=some ((k,l),row) ∧
      guardStage r m (rawOf (F m)) (k,l)=some row ∧ row.bit=v := by
  obtain ⟨k,l,hstage⟩:=fixed_guarded_stage r U hu F i j hcover
  let V:=PCMFiniteModel.asLarge U
  let P:=fun (v:Bool) m=>∃ row,
      guardedRuntime r m (rawOf (F m)) (schedule m)=some ((k,l),row) ∧
      guardStage r m (rawOf (F m)) (k,l)=some row ∧ row.bit=v
  have hsplit:V.mem (fun m=>P true m ∨ P false m):=by
    apply hstage.mono
    intro m hm
    obtain ⟨row,hr,hg⟩:=hm
    cases hb:row.bit
    · exact Or.inr ⟨row,hr,hg,hb⟩
    · exact Or.inl ⟨row,hr,hg,hb⟩
  rcases V.split hsplit with ht|hf
  · exact ⟨k,l,true,ht⟩
  · exact ⟨k,l,false,hf⟩

#print axioms rawOf_mark
#print axioms fixed_guarded_stage
#print axioms fixed_guarded_verdict
end
end ATG.PaperII.BatchPhysical2451
