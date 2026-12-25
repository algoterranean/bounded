import PaperIIIInterpreterOpcodeCheck
import PaperIIIInterpreterInitMemory
import PaperIIIInterpreterStreamTrace

namespace ATGPaperIIIInterpreterSlotExecution
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIINativeOnly
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterChronology
open ATGPaperIIIInterpreterCheckpoint ATGPaperIIIInterpreterAllCommands ATGPaperIIIInterpreterInitMemory
open ATGPaperIIIInterpreterOpcodeCheck ATGPaperIIIInterpreterSchedule

theorem stream_raw_length (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d : M.Num) :
    M.mul (nv M 24) (streamBlocks M g d)=M.mul (nv M 96) (streamSize M g d) := by
  let BF:=basic_facts M HV s
  unfold streamBlocks
  rw [←mul_assoc BF HV s,nv_mul BF]

/-- Every actual command slot of the verified supplied stream has its
    specified opcode and exactly the recorded native work action. -/
theorem encoded_slot_exec (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S)
    (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (hStart : BCheckpoint M (M.mul (nv M 24) x) (timeM M (streamBlocks M g d)) W
      (commandTime M (slotAddr M g S) 0) (state 0 0 r m a)) :
    ∃ u v : Nat,u<3 ∧ v<3 ∧
      BCheckpoint M (M.mul (nv M 24) x) (timeM M (streamBlocks M g d)) W
        (commandTime M (suc M (slotAddr M g S)) 0) (command (opcode M I G E S) r m a u v).dest ∧
      WorkAction M (M.mul (nv M 24) x) (timeM M (streamBlocks M g d)) W
        (commandTime M (slotAddr M g S) 0) (commandTime M (suc M (slotAddr M g S)) 0)
        u v (command (opcode M I G E S) r m a u v) := by
  let BF:=basic_facts M HV (fun _=>W)
  let n:=M.mul (nv M 24) x
  let T:=timeM M (streamBlocks M g d)
  have V : BView M n T C W F := B_view M HV n T C W F H.code H.trace
  have he := stream_raw_length M HV (fun _=>W) g d
  have hn : M.le (M.mul (nv M 96) (streamSize M g d)) n := by
    rw [←he]
    exact mul_mono_left BF HV (fun _=>W) _ _ _ hx
  have hT : M.le (suc M (M.mul (nv M 96) (streamSize M g d))) T := by
    rw [←he]
    unfold T timeM
    rw [add_comm BF HV (fun _=>W)]
    exact le_refl BF _
  have hJ := slot_bound BF HV (fun _=>W) g d S hS
  obtain ⟨u,v,hu,hv,hC,hWork⟩:=B_command_checkpoint M HV n T C W F V (slotAddr M g S) (streamSize M g d)
    hJ hn hT r m a hr hm ha hStart
  have ho := encoded_opcode_at M HV g d x I G E X F H.host H.data hx S hS
    (by have := opcode_range I G E S; omega)
  rw [ho,command_time_end M HV (fun _=>W)] at hC hWork
  exact ⟨u,v,hu,hv,hC,hWork⟩

end ATGPaperIIIInterpreterSlotExecution
#print axioms ATGPaperIIIInterpreterSlotExecution.stream_raw_length
#print axioms ATGPaperIIIInterpreterSlotExecution.encoded_slot_exec
