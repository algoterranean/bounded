import PaperIIPCMIndexScan
import PaperIIPCMGateWord
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMIndexGate
open PaperI.Native PCMKernelClosure

def wire (w : Word) : Word := List.replicate (left w).length true++[false]++right w

theorem wire_rep : WRep wire := by
  have h:=PCMWordCompFull.wordComp _ left ProducerBasic.unary_rep PCMLeft.left_rep
  have hp:=ProducerClockFields.append_rep _ _ h (ProducerBasic.const_rep [false])
  exact ProducerClockFields.append_rep _ _ hp PCMRight.right_rep

def selected (w : Word) : Word := PCMIndexScan.prefScan (wire w) 0
def valid (w : Word) : Bool := (ConePack.decode (right w)).isSome
def selectGated (w : Word) : Word := if valid w then selected w else []

theorem selected_rep : WRep selected := PCMWordCompFull.wordComp (fun w=>PCMIndexScan.prefScan w 0) wire PCMIndexScan.prefix_rep wire_rep

theorem valid_rep : BRep valid :=
  PCMBooleanComp.boolComp _ right PCMListSemantics.listOK_rep PCMRight.right_rep

theorem selectGated_rep : WRep selectGated := by
  have hb:=PCMBoolWordFull.boolWord valid valid_rep
  have hp:=ProducerClockFields.append_rep _ _ hb selected_rep
  have hw:=PCMWordCompFull.wordComp _ _ PCMGateWord.gateWord_rep hp
  have he:(fun w=>PCMGateWord.gateWord (asBit (valid w)++selected w))=selectGated:=by
    funext w
    cases h:valid w <;> simp [PCMGateWord.gateWord,asBit,selectGated,h]
  rw [he] at hw
  exact hw

#print axioms wire_rep
#print axioms selectGated_rep
end ATG.PaperII.PCMIndexGate
