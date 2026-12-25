import PaperIIPCMRecordTapeStep
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMRecordTapeExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordSlices PCMRecordHeadStep PCMRecordTapeStep ConePack

/-- Exact complete literal local field check, with no trusted decoded
head, action, or tape width. -/
theorem tapeStepCheck_exact (head old new write:Word) :
    tapeStepCheck (encode [head,old,new,write])=true ↔
      ∃ h a,decodeHot head.length head=some h ∧ decodeTrit write=some a ∧
        old.length=2*head.length ∧ new.length=2*head.length ∧
        new=old.take (2*h)++write++old.drop (2*h+2) := by
  constructor
  · intro H
    unfold tapeStepCheck at H
    simp only [Bool.and_eq_true] at H
    rcases H with ⟨⟨⟨⟨⟨⟨⟨har,hhot⟩,ht⟩,hlo⟩,hln⟩,hpre⟩,hpost⟩,hsel⟩
    obtain ⟨hf,hof,hnf,hwf⟩:=tapeFields head old new write
    rw [hf,hotShape_exact] at hhot
    rw [hwf,tritShape_exact] at ht
    obtain ⟨h,hh⟩:=Option.isSome_iff_exists.mp hhot
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp ht
    have hWidth:(tapeWidth (encode [head,old,new,write])).length=2*head.length:=by
      simp [tapeWidth,hf];omega
    have ho:old.length=2*head.length:=by
      have he:=(lengthW_exact _ _ _).mp hlo
      rw [hWidth,hof] at he
      exact he.symm
    have hn:new.length=2*head.length:=by
      have he:=(lengthW_exact _ _ _).mp hln
      rw [hWidth,hnf] at he
      exact he.symm
    have H':tapeStepCheck (encode [head,old,new,write])=true:=by
      unfold tapeStepCheck
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨har,(hotShape_exact _).mpr (by rw [hf,hh];rfl)⟩,
        by rw [hwf,tritShape_exact,ha];rfl⟩,hlo⟩,hln⟩,hpre⟩,hpost⟩,hsel⟩
    exact ⟨h,a,hh,ha,ho,hn,(tapeStepCheck_exact_valid head old new write hh ha ho hn).mp H'⟩
  · rintro ⟨h,a,hh,ha,ho,hn,H⟩
    exact (tapeStepCheck_exact_valid head old new write hh ha ho hn).mpr H

end ATG.PaperII.PCMRecordTapeExact

#print axioms ATG.PaperII.PCMRecordTapeExact.tapeStepCheck_exact
