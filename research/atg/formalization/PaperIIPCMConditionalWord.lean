import PaperIIProducerClockFields
import PaperIIPCMGateWord
import PaperIIPCMRecordFields
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMConditionalWord
open PaperI.Native PCMKernelClosure

/-- Actual native conditional word program: compute the two bounded streams,
then gate each by the real decision bit and concatenate the disjoint output. -/
theorem gate_rep (p : Word→Bool) (f : Word→Word) (hp:BRep p) (hf:WRep f) :
    WRep (fun w=>if p w then f w else []) := by
  have hb:=PCMBoolWordFull.boolWord p hp
  have hp' := ProducerClockFields.append_rep _ _ hb hf
  have h := PCMWordCompFull.wordComp PCMGateWord.gateWord _ PCMGateWord.gateWord_rep hp'
  have he:(fun w=>PCMGateWord.gateWord (asBit (p w)++f w))=(fun w=>if p w then f w else []):=by
    funext w
    cases h:p w <;> simp [PCMGateWord.gateWord,asBit,h]
  rw [he] at h
  exact h

theorem ifWord_rep (p : Word→Bool) (f g:Word→Word) (hp:BRep p) (hf:WRep f) (hg:WRep g) :
    WRep (fun w=>if p w then f w else g w) := by
  have hp' := PCMBooleanClosure.complement p hp
  have h := ProducerClockFields.append_rep _ _ (gate_rep p f hp hf) (gate_rep (fun w=> !p w) g hp' hg)
  have he:(fun w=>(if p w then f w else [])++(if !p w then g w else []))=
     (fun w=>if p w then f w else g w):=by
    funext w
    cases h:p w <;> simp [h]
  rw [he] at h
  exact h

#print axioms gate_rep
#print axioms ifWord_rep
end ATG.PaperII.PCMConditionalWord
