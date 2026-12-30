import TagFields

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMEnum PCMKernelClosure PCMRecordCompose PCMRecordFields PCMRecordLocal
open PaperI.Native ConePack
set_option maxHeartbeats 150000

theorem rowCode_nonempty (r : BatchModel.Row) : rowEncode r≠[] := by
  unfold rowEncode encode
  simp [RawParser.pairEncode]

theorem tagOutput_exact (r : Routine) (s : Word→Word)
    (h : ∀ m F G H, s (input m F G H)=((stageData r m F G H).map rowEncode).getD [])
    (m : Nat) (F G H N : Word) :
    tagOutput s (resultInput m F G H N)=match stageData r m F G H with
      | none=>true::N
      | some row=>[false,row.bit] := by
  unfold tagOutput hit answer continuation selectedWord
  rw [resultArg_exact,h]
  have h4 : nth 4 (resultInput m F G H N)=N := nth_encode _ _ (by simp)
  cases he:stageData r m F G H with
  | none => simp [he,h4]
  | some row =>
    simp only [Option.map_some,Option.getD_some]
    have hne : (rowEncode row == [])=false := by
      apply Bool.eq_false_of_not_eq_true
      intro hp
      exact rowCode_nonempty row (beq_iff_eq.mp hp)
    simp only [hne,Bool.not_false,ite_true]
    unfold rowEncode
    rw [nth_encode _ _ (by simp)]
    rfl

theorem actual_tagOutput (r : Routine) :
    ∃ f : Word→Word,WRep f ∧ ∀ m F G H N,
      f (resultInput m F G H N)=match stageData r m F G H with
      | none=>true::N
      | some row=>[false,row.bit] := by
  obtain ⟨s,hs,he⟩:=actual_dynamic_output r
  exact ⟨tagOutput s,tagOutput_rep s hs,tagOutput_exact r s he⟩

#print axioms rowCode_nonempty
#print axioms tagOutput_exact
#print axioms actual_tagOutput
end ATG.PaperII.BatchDynamic2468
