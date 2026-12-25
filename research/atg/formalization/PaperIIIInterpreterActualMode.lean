import PaperIIIInterpreterActualSlot

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- The actual OR/AND mode is read from the original finite command state.
    AND mode is 0. -/
def andCodes : List Nat := [state 0 0 0 0 0,state 0 0 0 0 1,state 0 0 1 0 0,state 0 0 1 0 1]
def CmdAnd (M : Model) (n T : M.Num) (W : M.Str) (k : M.Num) : Prop :=
  ∃ c∈andCodes,CmdRead M n T W k (nv M c)
def cmdAndP (n T k : E) : P := anyP (andCodes.map fun c=>cmdBitP n T k (numeral c))

theorem cmdAnd_sem (M : Model) (ns : NEnv M) (W : M.Str) (b : Nat) (n T k : E) :
    Eval M ns (fun _=>W) (cmdAndP n T k b) ↔
      CmdAnd M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) := by
  unfold cmdAndP CmdAnd
  rw [anyP_sem]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
    exact ⟨c,hc,by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using
      (cmdBit_sem M ns W b n T k (numeral c)).mp h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(cmdBit_sem M ns W b n T k (numeral c)).mpr
      (by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using h)⟩

theorem andCodes_spec (r m a : Nat) (hr:r<2) (hm:m<2) (ha:a<2) :
    state 0 0 r m a∈andCodes ↔ m=0 := by
  have hR:r=0∨r=1:=by omega
  have hM:m=0∨m=1:=by omega
  have hA:a=0∨a=1:=by omega
  rcases hR with rfl|rfl <;> rcases hM with rfl|rfl <;> rcases hA with rfl|rfl <;> decide

theorem andCodes_live (c : Nat) (hc:c∈andCodes) : c<Bq := by
  simp only [andCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> decide

theorem mode_at_state (M : Model) (HV : Satisfies M V0.Axiom) (n T k : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a)) :
    CmdAnd M n T W k ↔ m=0 := by
  constructor
  · rintro ⟨c,hc,h⟩
    have he:=actual_state_unique M HV n T _ W Shape _ _ (state_bound _ _ _ _ _ (by decide) (by decide) hr hm ha)
      (andCodes_live _ hc) H h
    exact (andCodes_spec _ _ _ hr hm ha).mp (he.symm ▸ hc)
  · intro he
    exact ⟨state 0 0 r m a,(andCodes_spec _ _ _ hr hm ha).mpr he,H⟩

theorem slot_acc_mode (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k : M.Num) (W : M.Str) (o : Nat) (H : SlotExec M n T W k o) :
    ∃ r m a u v : Nat,r<2 ∧ m<2 ∧ a<2 ∧ u<3 ∧ v<3 ∧
      (CmdAnd M n T W k ↔ m=0) ∧
      (CmdAcc M n T W k ↔ a=1) ∧
      (CmdAnd M n T W (suc M k) ↔ modeNext o m=0) ∧
      (CmdAcc M n T W (suc M k) ↔ accNext o r m a u v=1) := by
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,hu,hv,hC,hC',A⟩:=H
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at hC'
  exact ⟨r,m,a,u,v,hr,hm,ha,hu,hv,
    mode_at_state M HV n T k W S0 r m a hr hm ha hC,
    acc_at_state M HV n T k W S0 r m a hr hm ha hC,
    mode_at_state M HV n T _ W S1 _ _ _ hr' hm' ha' hC',
    acc_at_state M HV n T _ W S1 _ _ _ hr' hm' ha' hC'⟩

theorem begin_slot_flags (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k : M.Num) (W : M.Str) (andGate : Bool) (H : SlotExec M n T W k (if andGate then 4 else 3)) :
    (CmdAnd M n T W (suc M k) ↔ andGate=true) ∧ (CmdAcc M n T W (suc M k) ↔ andGate=true) := by
  obtain ⟨r,m,a,u,v,hr,hm,ha,hu,hv,_,_,hm',ha'⟩:=slot_acc_mode M HV n T k W _ H
  cases andGate <;> simp [modeNext,accNext] at hm' ha' ⊢ <;> exact ⟨hm',ha'⟩

theorem slot_mode_keep (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k : M.Num) (W : M.Str) (o : Nat) (H : SlotExec M n T W k o)
    (h3:o≠3) (h4:o≠4) :
    CmdAnd M n T W (suc M k) ↔ CmdAnd M n T W k := by
  obtain ⟨r,m,a,u,v,hr,hm,ha,hu,hv,hm0,_,hm1,_⟩:=slot_acc_mode M HV n T k W o H
  simp only [modeNext,h3,h4,if_false] at hm1
  exact hm1.trans hm0.symm

theorem slot_acc_keep (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k : M.Num) (W : M.Str) (o : Nat) (H : SlotExec M n T W k o)
    (h3:o≠3) (h4:o≠4) (h6:o≠6) :
    CmdAcc M n T W (suc M k) ↔ CmdAcc M n T W k := by
  obtain ⟨r,m,a,u,v,hr,hm,ha,hu,hv,_,ha0,_,ha1⟩:=slot_acc_mode M HV n T k W o H
  simp only [accNext,h3,h4,h6,if_false] at ha1
  exact ha1.trans ha0.symm

theorem actual_begin_flags (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y : M.Num) (hz : strict M z d) (hy : strict M y g) :
    (CmdAnd M (streamRaw M x) (streamTime M g d) W (readIndex M g z y M.zero) ↔ M.bit (pairM M (suc M z) y) G) ∧
    (readAcc M g (streamRaw M x) (streamTime M g d) W z y M.zero ↔ M.bit (pairM M (suc M z) y) G) := by
  classical
  let BF:=basic_facts M HV (fun _=>W)
  have h := actual_slot_exec M HV g d x I G E X F C W H hx (.beginGate z y) ⟨hz,hy⟩
  simp only [opcode] at h
  let b : Bool := decide (M.bit (pairM M (suc M z) y) G)
  have hb : (if M.bit (pairM M (suc M z) y) G then 4 else 3) = (if b then 4 else 3) := by simp [b]
  rw [hb] at h
  have hF := begin_slot_flags M HV _ _ _ W b h
  rw [readAcc,readIndex_begin BF HV (fun _=>W)]
  simpa [b] using hF

end ATGPaperIIIInterpreterSchedule

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint ATGPaperIIIInterpreterGrant
open PaperI.NativeFormula ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false

def flagNums (n T start : M.Num) : NEnv M := fun i=>if i=0 then n else if i=1 then T else start
def segmentAndFormula : Formula :=
  let u:=free 0; let n:=free 1; let T:=free 2; let start:=free 3
  (iff (cmdAndP n T (add start u)) (cmdAndP n T start)) 0

theorem segmentAnd_sem (M : Model) (n T start u : M.Num) (W : M.Str) :
    Eval M (push u (flagNums n T start)) (fun _=>W) segmentAndFormula ↔
      (CmdAnd M n T W (M.add start u) ↔ CmdAnd M n T W start) := by
  simp only [segmentAndFormula,iff,PaperI.NativeFormula.and,imp,Eval,cmdAnd_sem,free,add,evalTerm,
    push,flagNums,Nat.one_ne_zero,if_true,if_false]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem command_mode_segment (M : Model) (HV : Satisfies M V0.Axiom)
    (n T start len : M.Num) (W : M.Str)
    (H : ∀ u,strict M u len→(CmdAnd M n T W (suc M (M.add start u)) ↔ CmdAnd M n T W (M.add start u))) :
    CmdAnd M n T W (M.add start len) ↔ CmdAnd M n T W start := by
  let BF:=basic_facts M HV (fun _=>W)
  apply (segmentAnd_sem M n T start len W).mp
  apply bounded_induction BF HV segmentAndFormula (flagNums n T start) (fun _=>W) len
  · apply (segmentAnd_sem M n T start M.zero W).mpr
    rw [BF.B3]
  · intro u hu ih
    apply (segmentAnd_sem M n T start (suc M u) W).mpr
    rw [BF.B4,H u hu,(segmentAnd_sem M n T start u W).mp ih]

theorem actual_read_mode (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y u : M.Num) (hz : strict M z d) (hy : strict M y g)
    (hu : M.le u g) :
    CmdAnd M (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) ↔ M.bit (pairM M (suc M z) y) G := by
  let BF:=basic_facts M HV (fun _=>W)
  have hSeg : CmdAnd M (streamRaw M x) (streamTime M g d) W (M.add (readIndex M g z y M.zero) u) ↔
      CmdAnd M (streamRaw M x) (streamTime M g d) W (readIndex M g z y M.zero) := by
    apply command_mode_segment M HV _ _ _ _ W
    intro v hv
    have hvg := strict_le_trans BF HV (fun _=>W) _ _ _ hv hu
    have hSlot := actual_slot_exec M HV g d x I G E X F C W H hx (.readGate z y v) ⟨hz,hy,hvg⟩
    have hEq : slotAddr M g (.readGate z y v)=M.add (readIndex M g z y M.zero) v :=
      read_index_offset BF HV (fun _=>W) g z y v
    rw [←hEq]
    apply slot_mode_keep M HV _ _ _ W _ hSlot
    all_goals simp only [opcode]; split <;> decide
  rw [read_index_offset BF HV (fun _=>W),hSeg]
  exact (actual_begin_flags M HV g d x I G E X F C W H hx z y hz hy).1

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.cmdAnd_sem
#print axioms ATGPaperIIIInterpreterSchedule.andCodes_spec
#print axioms ATGPaperIIIInterpreterSchedule.andCodes_live
#print axioms ATGPaperIIIInterpreterSchedule.mode_at_state
#print axioms ATGPaperIIIInterpreterSchedule.slot_acc_mode
#print axioms ATGPaperIIIInterpreterSchedule.begin_slot_flags
#print axioms ATGPaperIIIInterpreterSchedule.slot_mode_keep
#print axioms ATGPaperIIIInterpreterSchedule.slot_acc_keep
#print axioms ATGPaperIIIInterpreterSchedule.actual_begin_flags
#print axioms ATGPaperIIIInterpreterSchedule.segmentAnd_sem
#print axioms ATGPaperIIIInterpreterSchedule.command_mode_segment
#print axioms ATGPaperIIIInterpreterSchedule.actual_read_mode
