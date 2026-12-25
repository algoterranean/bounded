import PaperIIPCMNativeComplete
import PaperIIPCMVerifyPreparedReduction
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMIOUSMask1068
open PaperI.Native PCMKernelClosure PCMClockedChecker PCMClocked PCMClosure PCMEnum
open PCMVerifyPreparedReduction

/-- Malformed two-bit formula: rejecting for every assignment, but genuinely
marked so the ordinary WRep output contract is respected. -/
def bad:Word:=[false]
theorem bad_reject (a:Word):V (mark bad) a=false:=by
  have h:RawParser.parse (mark bad)=none:=rfl
  simp [RawParser.verify,h]

def maskRaw (s r:Routine)(w:Word):Word:=
  if decisionRaw s w && validMark (searchRaw r w) then strip (searchRaw r w) else bad

theorem maskRaw_rep (s r:Routine):WRep (maskRaw s r):=by
  let K:=PCMNativeComplete.nativeKernels
  have hm:BRep (fun w=>validMark (searchRaw r w)):=
    K.boolComp _ _ validMark_rep (K.runSearch r)
  have hp:BRep (fun w=>decisionRaw s w && validMark (searchRaw r w)):=
    K.conjunction _ _ (decisionRaw_rep s) hm
  have hw:WRep (fun w=>strip (searchRaw r w)):=K.wordComp _ _ K.stripMarker (K.runSearch r)
  exact PCMConditionalWord.ifWord_rep _ _ _ hp hw (ProducerBasic.const_rep _)

/-- Preserve all genuine positive verifier facts, not literal malformed
strings. This deliberately avoids falsely requiring every H output to be
marked: malformed H outputs have no verifying assignments. -/
theorem mask_sem (s r:Routine)(w a:Word):
    V (mark (maskRaw s r w)) a=true ↔ decisionRaw s w=true ∧ V (searchRaw r w) a=true:=by
  unfold maskRaw
  by_cases h:(decisionRaw s w && validMark (searchRaw r w))=true
  · have hh:decisionRaw s w=true ∧ validMark (searchRaw r w)=true:=by simpa only [Bool.and_eq_true] using h
    obtain ⟨hs,hm⟩:=hh
    have he:mark (strip (searchRaw r w))=searchRaw r w:=beq_iff_eq.mp hm
    rw [if_pos h,he,hs]
    simp
  · rw [if_neg h,bad_reject]
    constructor
    · intro h;contradiction
    · rintro ⟨hs,hv⟩
      exact False.elim (h (by simp [hs,(verify_true_marked hv).1]))

theorem mask_FP (s r:Routine):FP (fun m=>mark (maskRaw s r (List.replicate m true))):=
  FP_of_WRep (maskRaw_rep s r)

theorem masked_H (s:Routine)(i m:Nat)(a:Word):
    V (mark (maskRaw s (routineAt i) (List.replicate m true))) a=true ↔
      decisionValue s (PCMBatch.unaryInput m)=true ∧ V (H i m) a=true:=
  mask_sem _ _ _ _

#print axioms maskRaw_rep
#print axioms mask_sem
#print axioms masked_H
end ATG.PaperII.PCMIOUSMask1068
