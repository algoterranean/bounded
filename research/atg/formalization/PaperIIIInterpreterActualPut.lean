import PaperIIIInterpreterActualRead

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false

/-- Real Put writes actual pre-command accumulator to the physical destination
    head cell, with unchanged role. -/
theorem slot_put_value (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (H : SlotExec M n T W k 7)
    (hh : M.le h T) (hHead : DestHeadAt M n T W k h) :
    CmdValue M true n T W (suc M k) h ↔ CmdAcc M n T W k := by
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=H
  obtain ⟨hr',hm',ha'⟩:=flags_bounds 7 r m a u v hr hm ha
  rw [command_dest_exact] at hC'
  have he : roleNext 7 r=r := rfl
  have hV := value_at_state M HV n T _ h W S1 true _ _ _ hr' hm' ha' hC'
  rw [hV,if_pos rfl,he,acc_at_state M HV n T k W S0 r m a hr hm ha hC]
  have hWrite := action_write_head M HV n T k h W (1-r) u v (by omega) hh S0
    (command 7 r m a u v) A (hHead r m a hr hm ha hC)
  rw [hWrite]
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> simp [command]

def segmentAccFormula : Formula :=
  let u:=free 0; let n:=free 1; let T:=free 2; let start:=free 3
  (iff (cmdAccP n T (add start u)) (cmdAccP n T start)) 0

theorem segmentAcc_sem (M : Model) (n T start u : M.Num) (W : M.Str) :
    Eval M (push u (flagNums n T start)) (fun _=>W) segmentAccFormula ↔
      (CmdAcc M n T W (M.add start u) ↔ CmdAcc M n T W start) := by
  simp only [segmentAccFormula,iff,PaperI.NativeFormula.and,imp,Eval,cmdAcc_sem,free,add,evalTerm,
    push,flagNums,Nat.one_ne_zero,if_true,if_false]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem command_acc_segment (M : Model) (HV : Satisfies M V0.Axiom)
    (n T start len : M.Num) (W : M.Str)
    (H : ∀ u,strict M u len→(CmdAcc M n T W (suc M (M.add start u)) ↔ CmdAcc M n T W (M.add start u))) :
    CmdAcc M n T W (M.add start len) ↔ CmdAcc M n T W start := by
  let BF:=basic_facts M HV (fun _=>W)
  apply (segmentAcc_sem M n T start len W).mp
  apply bounded_induction BF HV segmentAccFormula (flagNums n T start) (fun _=>W) len
  · apply (segmentAcc_sem M n T start M.zero W).mpr
    rw [BF.B3]
  · intro u hu ih
    apply (segmentAcc_sem M n T start (suc M u) W).mpr
    rw [BF.B4,H u hu,(segmentAcc_sem M n T start u W).mp ih]

/-- Actual accumulator is unchanged during all g rewind commands. The
    proof is literal bounded induction on the supplied trace. -/
theorem actual_acc_at_put (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y : M.Num) (hz : strict M z d) (hy : strict M y g) :
    CmdAcc M (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) ↔
      readAcc M g (streamRaw M x) (streamTime M g d) W z y g := by
  let BF:=basic_facts M HV (fun _=>W)
  rw [put_index BF HV (fun _=>W),readAcc]
  apply command_acc_segment M HV _ _ _ _ W
  intro u hu
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.rewindGate z y u) ⟨hz,hy,hu⟩
  have hEq : slotAddr M g (.rewindGate z y u)=M.add (readIndex M g z y g) u :=
    rewind_index_offset BF HV (fun _=>W) g z y u
  rw [←hEq]
  exact slot_acc_keep M HV _ _ _ W 2 hSlot (by decide) (by decide) (by decide)

/-- Genuine put of the read-fold value from the same actual history. -/
theorem actual_put_value (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y : M.Num) (hz : strict M z d) (hy : strict M y g)
    (hHead : DestHeadAt M (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) y) :
    CmdValue M true (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g (.putGate z y))) y ↔
      readAcc M g (streamRaw M x) (streamTime M g d) W z y g := by
  let BF:=basic_facts M HV (fun _=>W)
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.putGate z y) ⟨hz,hy⟩
  have hh := le_trans BF HV (fun _=>W) _ _ _ hy.1 (streamWidth_time M HV (fun _=>W) g d)
  exact (slot_put_value M HV _ _ _ _ W hSlot hh hHead).trans
    (actual_acc_at_put M HV g d x I G E X F C W H hx z y hz hy)

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.slot_put_value
#print axioms ATGPaperIIIInterpreterSchedule.segmentAcc_sem
#print axioms ATGPaperIIIInterpreterSchedule.command_acc_segment
#print axioms ATGPaperIIIInterpreterSchedule.actual_acc_at_put
#print axioms ATGPaperIIIInterpreterSchedule.actual_put_value
