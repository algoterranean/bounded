import PaperIIIInterpreterWorkEffects
import PaperIIIInterpreterGateAssembly
import PaperIIIInterpreterOpcodeCheck
import PaperIIIInterpreterAllCommands

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterAllCommands ATGPaperIIIInterpreterOpcodeCheck
open ATGPaperIIIInterpreterGrant
open PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def streamRaw (M : Model) (x : M.Num) := M.mul (nv M 24) x
def streamTime (M : Model) (g d : M.Num) := ATGPaperIIINativeOnly.timeM M (streamBlocks M g d)

theorem streamTime_exact (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d : M.Num) :
    streamTime M g d=cmdTime M (streamSize M g d) := by
  let F:=basic_facts M HV s
  unfold streamTime ATGPaperIIINativeOnly.timeM streamBlocks cmdTime
  rw [←mul_assoc F HV s,nv_mul F,add_comm F HV s]
  rfl

theorem streamRaw_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d x : M.Num)
    (hx : M.le (streamBlocks M g d) x) :
    M.le (M.mul (nv M 96) (streamSize M g d)) (streamRaw M x) := by
  let F:=basic_facts M HV s
  have H:=mul_mono_left F HV s _ _ (nv M 24) hx
  unfold streamBlocks at H
  rw [←mul_assoc F HV s,nv_mul F] at H
  exact H

theorem streamWidth_time (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d : M.Num) :
    M.le g (streamTime M g d) := by
  let F:=basic_facts M HV s
  have hg : M.le g (streamSize M g d):=F.B8 _ _
  have hM:=mul_mono F HV s (nv M 1) (nv M 96) (streamSize M g d) (nv_le F _ _ (by decide))
  rw [nv_one F HV s,ATGPaperIIIBitGuardModel.one_mul F HV s] at hM
  rw [streamTime_exact M HV s]
  exact le_trans F HV s _ _ _ hg (le_suc F _ _ hM)

structure SlotExec (M : Model) (n T : M.Num) (W : M.Str) (j : M.Num) (o : Nat) : Prop where
  shape : LocalShape M (nv M Bq) n T (cmdTime M j) (BRead M n T W (cmdTime M j))
  shape' : LocalShape M (nv M Bq) n T (cmdTime M (suc M j)) (BRead M n T W (cmdTime M (suc M j)))
  run : ∃ r m a u v : Nat,r<2 ∧ m<2 ∧ a<2 ∧ u<3 ∧ v<3 ∧
    BState M n T W (cmdTime M j) (state 0 0 r m a) ∧
    BState M n T W (cmdTime M (suc M j)) (command o r m a u v).dest ∧
    WorkAction M n T W (cmdTime M j) (cmdTime M (suc M j)) u v (command o r m a u v)

theorem actual_slot_exec (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S) :
    SlotExec M (streamRaw M x) (streamTime M g d) W (slotAddr M g S) (opcode M I G E S) := by
  let s : SEnv M:=fun _=>W
  let BF:=basic_facts M HV s
  let n:=streamRaw M x
  let T:=streamTime M g d
  let J:=streamSize M g d
  let j:=slotAddr M g S
  have V : BView M n T C W F := B_view M HV n T C W F H.code H.trace
  have hj := slot_bound BF HV s g d S hS
  have hn:=streamRaw_bound M HV s g d x hx
  have ht : M.le (suc M (M.mul (nv M 96) J)) T := by
    change M.le (cmdTime M (streamSize M g d)) (streamTime M g d)
    rw [streamTime_exact M HV s];exact le_refl BF _
  obtain ⟨r,m,a,hr,hm,ha,hC⟩:=all_command_checkpoints M HV n T C W F V J hn ht j hj.1
  obtain ⟨u,v,hu,hv,hC',A⟩:=B_command_checkpoint M HV n T C W F V j J hj hn ht r m a hr hm ha hC
  have he:=encoded_opcode_at M HV g d x I G E X F H.host H.data hx S hS
    (lt_trans (opcode_range I G E S) (by decide : 10<16))
  change opcodeAt M F j=opcode M I G E S at he
  simp only [he,command_time_end M HV s,command_time_zero M HV s] at hC' A
  rw [command_time_zero M HV s] at hC
  have hTime (l : M.Num) (hl:M.le l J) : M.le (cmdTime M l) T := by
    exact le_trans BF HV s _ _ _ (suc_le_suc BF _ _ (mul_mono_left BF HV s _ _ _ hl)) ht
  exact ⟨V.shape _ (hTime j hj.1),V.shape _ (hTime _ (suc_le_of_strict BF _ _ hj)),
    r,m,a,u,v,hr,hm,ha,hu,hv,hC.1,hC'.1,A⟩

theorem layer_opcode_nonload (M : Model) (I G E : M.Str) (S : Slot M) (h:outerTag M S=2) :
    2≤opcode M I G E S := by
  classical
  cases S <;> simp_all [outerTag,opcode] <;> split <;> omega

theorem layer_opcode_nonswap (M : Model) (I G E : M.Str) (S : Slot M) (h : layerTag M S≠2) :
    opcode M I G E S≠9 := by
  classical
  cases S <;> simp_all [layerTag,opcode] <;> split <;> omega

theorem slot_opcode_nonput (M : Model) (I G E : M.Str) (S : Slot M)
    (h : ∀ z x,S≠.putGate z x) : opcode M I G E S≠7 := by
  classical
  cases S <;> simp_all [opcode] <;> split <;> omega

theorem actual_layer_source_keep (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S)
    (hO : outerTag M S=2) (hL : layerTag M S≠2) (h : M.Num) (hh : strict M h g) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g S)) h ↔
      CmdValue M false (streamRaw M x) (streamTime M g d) W (slotAddr M g S) h := by
  let s : SEnv M:=fun _=>W
  let BF:=basic_facts M HV s
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=actual_slot_exec M HV g d x I G E X F C W H hx S hS
  exact command_source_keep M HV _ _ _ _ W _ _ _ _ _ _ hr hm ha (layer_opcode_nonload M I G E S hO)
    (layer_opcode_nonswap M I G E S hL) (le_trans BF HV s _ _ _ hh.1 (streamWidth_time M HV s g d))
    S0 S1 hC hC' A

theorem actual_slot_dest_keep_nonput (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S)
    (hNotPut : ∀ z a,S≠.putGate z a) (hL : layerTag M S≠2) (h : M.Num) (hh : strict M h g) :
    CmdValue M true (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g S)) h ↔
      CmdValue M true (streamRaw M x) (streamTime M g d) W (slotAddr M g S) h := by
  let s : SEnv M:=fun _=>W
  let BF:=basic_facts M HV s
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=actual_slot_exec M HV g d x I G E X F C W H hx S hS
  exact command_dest_keep M HV _ _ _ _ W _ _ _ _ _ _ hr hm ha (slot_opcode_nonput M I G E S hNotPut)
    (layer_opcode_nonswap M I G E S hL) (le_trans BF HV s _ _ _ hh.1 (streamWidth_time M HV s g d))
    S0 S1 hC hC' A

theorem actual_swap (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z h : M.Num) (hz : strict M z d) (hh : strict M h g) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g (.swap z))) h ↔
      CmdValue M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.swap z)) h := by
  let s : SEnv M:=fun _=>W
  let BF:=basic_facts M HV s
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=actual_slot_exec M HV g d x I G E X F C W H hx (.swap z) hz
  exact command_swap_value M HV _ _ _ _ W _ _ _ _ _ hr hm ha
    (le_trans BF HV s _ _ _ hh.1 (streamWidth_time M HV s g d)) S0 S1 hC hC' A

#print axioms streamTime_exact
#print axioms streamRaw_bound
#print axioms streamWidth_time
#print axioms actual_slot_exec
#print axioms actual_layer_source_keep
#print axioms actual_slot_dest_keep_nonput
#print axioms actual_swap
end ATGPaperIIIInterpreterSchedule
