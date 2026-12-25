import PaperIIIInterpreterActualMode

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Role-relative head position, expressed on the actual finite state and
    actual work head, so no additional abstract tape or witness. -/
def SourceHeadAt (M : Model) (n T : M.Num) (W : M.Str) (k h : M.Num) : Prop :=
  ∀ r m a : Nat,r<2→m<2→a<2→BState M n T W (cmdTime M k) (state 0 0 r m a)→
    BHead M n T W (cmdTime M k) r h

def DestHeadAt (M : Model) (n T : M.Num) (W : M.Str) (k h : M.Num) : Prop :=
  ∀ r m a : Nat,r<2→m<2→a<2→BState M n T W (cmdTime M k) (state 0 0 r m a)→
    BHead M n T W (cmdTime M k) (1-r) h

theorem scanned_source_value (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (o r m a u v : Nat) (hr:r<2) (hm:m<2) (ha:a<2)
    (hh : M.le h T) (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a))
    (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v (command o r m a u v))
    (hHead : SourceHeadAt M n T W k h) :
    CmdValue M false n T W k h ↔ scanned r u v=2 := by
  have Hread : ∃ p,M.le p T ∧ BHead M n T W (cmdTime M k) r p ∧
      BCell M n T W (cmdTime M k) r p (nv M (scanned r u v)) := by
    have he : r=0∨r=1 := by omega
    rcases he with rfl|rfl
    · exact A.1
    · exact A.2.1
  obtain ⟨p,hp,hH,hC⟩:=Hread
  have he := head_unique M HV n T (cmdTime M k) W Shape r hr p h hp hh hH (hHead r m a hr hm ha H)
  subst p
  rw [value_at_state M HV n T k h W Shape false r m a hr hm ha H]
  exact cell_at_digit M HV n T k h W r (scanned r u v) hC

/-- Exact local read recurrence for actual B command. Mode is not assumed;
    it is read from actual state. All scan values derive from actual W. -/
theorem slot_read_logic (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (sel : Bool) (H : SlotExec M n T W k (if sel then 6 else 5))
    (hh : M.le h T) (hHead : SourceHeadAt M n T W k h) :
    (CmdAnd M n T W k→(CmdAcc M n T W (suc M k) ↔
      CmdAcc M n T W k ∧ (sel=true→CmdValue M false n T W k h))) ∧
    (¬CmdAnd M n T W k→(CmdAcc M n T W (suc M k) ↔
      CmdAcc M n T W k ∨ (sel=true∧CmdValue M false n T W k h))) := by
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=H
  let o : Nat := if sel then 6 else 5
  have hV := scanned_source_value M HV n T k h W o r m a u v hr hm ha hh S0 hC A hHead
  have hAnd := mode_at_state M HV n T k W S0 r m a hr hm ha hC
  have hAcc := acc_at_state M HV n T k W S0 r m a hr hm ha hC
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at hC'
  have hAcc' := acc_at_state M HV n T _ W S1 (roleNext o r) (modeNext o m) (accNext o r m a u v) hr' hm' ha' hC'
  rw [hAnd,hAcc,hAcc',hV]
  constructor
  · intro hmode
    subst m
    cases sel <;> simp [o,accNext,foldBit,tritBit]
    by_cases h:scanned r u v=2 <;> simp [h]
  · intro hmode
    have hm' : m=1 := by omega
    subst m
    cases sel <;> simp [o,accNext,foldBit,tritBit]
    by_cases h:scanned r u v=2 <;> simp [h] <;> omega

theorem actual_read_logic (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y u : M.Num)
    (hz : strict M z d) (hy : strict M y g) (hu : strict M u g)
    (hHead : SourceHeadAt M (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u) :
    (M.bit (pairM M (suc M z) y) G→
      (readAcc M g (streamRaw M x) (streamTime M g d) W z y (suc M u) ↔
      readAcc M g (streamRaw M x) (streamTime M g d) W z y u ∧
        (Selected M E z y u→CmdValue M false (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u))) ∧
    (¬M.bit (pairM M (suc M z) y) G→
      (readAcc M g (streamRaw M x) (streamTime M g d) W z y (suc M u) ↔
      readAcc M g (streamRaw M x) (streamTime M g d) W z y u ∨
        (Selected M E z y u∧CmdValue M false (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u))) := by
  classical
  let BF:=basic_facts M HV (fun _=>W)
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.readGate z y u) ⟨hz,hy,hu⟩
  change SlotExec M _ _ W (readIndex M g z y u) (if Selected M E z y u then 6 else 5) at hSlot
  let b : Bool := decide (Selected M E z y u)
  have hb : (if Selected M E z y u then 6 else 5)=(if b then 6 else 5) := by simp [b]
  rw [hb] at hSlot
  have hh := le_trans BF HV (fun _=>W) _ _ _ hu.1 (streamWidth_time M HV (fun _=>W) g d)
  have hLogic:=slot_read_logic M HV _ _ _ u W b hSlot hh hHead
  have hMode:=actual_read_mode M HV g d x I G E X F C W H hx z y u hz hy hu.1
  unfold readAcc
  rw [readIndex_suc BF HV (fun _=>W)]
  simpa [hMode,b] using hLogic

theorem actual_LocalReadLaws (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x)
    (hHeads : ∀ z y u,strict M z d→strict M y g→strict M u g→
      SourceHeadAt M (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u) :
    LocalReadLaws M g d (streamRaw M x) (streamTime M g d) G E W := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z y hz hy hG
    exact (actual_begin_flags M HV g d x I G E X F C W H hx z y hz hy).2.mpr hG
  · intro z y hz hy hG hA
    exact hG ((actual_begin_flags M HV g d x I G E X F C W H hx z y hz hy).2.mp hA)
  · intro z y u hz hy hu hG
    exact (actual_read_logic M HV g d x I G E X F C W H hx z y u hz hy hu (hHeads z y u hz hy hu)).1 hG
  · intro z y u hz hy hu hG
    exact (actual_read_logic M HV g d x I G E X F C W H hx z y u hz hy hu (hHeads z y u hz hy hu)).2 hG

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.scanned_source_value
#print axioms ATGPaperIIIInterpreterSchedule.slot_read_logic
#print axioms ATGPaperIIIInterpreterSchedule.actual_read_logic
#print axioms ATGPaperIIIInterpreterSchedule.actual_LocalReadLaws
