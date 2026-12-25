import PaperIIIInterpreterActualPut
import PaperIIIInterpreterHeads

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false

theorem sourceHead_of_cmd (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str)
    (S : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (H : CmdHead M false n T W k h) : SourceHeadAt M n T W k h := by
  intro r m a hr hm ha hC
  exact (cmdHead_at_state M HV n T k h W S false r m a hr hm ha hC).mp H

theorem destHead_of_cmd (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str)
    (S : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (H : CmdHead M true n T W k h) : DestHeadAt M n T W k h := by
  intro r m a hr hm ha hC
  exact (cmdHead_at_state M HV n T k h W S true r m a hr hm ha hC).mp H

theorem slot_other_value (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k p h : M.Num) (W : M.Str) (o : Nat) (dst : Bool)
    (H : SlotExec M n T W k o) (hswap:o≠9) (hp : M.le p T) (hh : M.le h T)
    (hHead : CmdHead M dst n T W k p) (hne:h≠p) :
    CmdValue M dst n T W (suc M k) h ↔ CmdValue M dst n T W k h := by
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=H
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at hC'
  rw [value_at_state M HV n T _ h W S1 dst _ _ _ hr' hm' ha' hC',
    value_at_state M HV n T _ h W S0 dst _ _ _ hr hm ha hC]
  simp only [roleNext,hswap,if_false]
  let j:=if dst then 1-r else r
  have hj : j<2 := by unfold j;split <;> omega
  exact action_other_cell M HV n T k p h W j u v hj hp hh S0 _ A
    ((cmdHead_at_state M HV n T k p W S0 dst r m a hr hm ha hC).mp hHead) hne

theorem slot_load_value (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k p : M.Num) (W : M.Str) (b : Bool) (H : SlotExec M n T W k (if b then 1 else 0))
    (hp : M.le p T) (hHead : CmdHead M false n T W k p) :
    CmdValue M false n T W (suc M k) p ↔ b=true := by
  obtain ⟨S0,S1,r,m,a,u,v,hr,hm,ha,_,_,hC,hC',A⟩:=H
  let o : Nat:=if b then 1 else 0
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  have hC'' : BState M n T W (cmdTime M (suc M k)) (state 0 0 (roleNext o r) (modeNext o m) (accNext o r m a u v)) := by
    rw [←command_dest_exact];exact hC'
  rw [value_at_state M HV n T _ p W S1 false _ _ _ hr' hm' ha' hC'']
  have he : roleNext o r=r := by cases b <;> rfl
  simp only [Bool.false_eq_true,if_false,he]
  have hWrite := action_write_head M HV n T k p W r u v hr hp S0 (command o r m a u v) A
    ((cmdHead_at_state M HV n T k p W S0 false r m a hr hm ha hC).mp hHead)
  rw [hWrite]
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> cases b <;> simp [command,o]

/-- The exact logical effects on the load region, from actual heads. -/
theorem actual_load_from_head (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (u : M.Num) (hu : strict M u g)
    (hHead : CmdHead M false (streamRaw M x) (streamTime M g d) W u u) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (suc M u) u ↔ M.bit u I := by
  classical
  let BF:=basic_facts M HV (fun _=>W)
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.load u) hu
  change SlotExec M _ _ W u (if M.bit u I then 1 else 0) at hSlot
  let b : Bool := decide (M.bit u I)
  have hb : (if M.bit u I then 1 else 0)=(if b then 1 else 0) := by simp [b]
  rw [hb] at hSlot
  have H' := slot_load_value M HV _ _ _ _ W b hSlot
    (le_trans BF HV (fun _=>W) _ _ _ hu.1 (streamWidth_time M HV (fun _=>W) g d)) hHead
  simpa [b] using H'

theorem actual_load_other_from_head (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (u h : M.Num) (hu : strict M u g) (hh : strict M h g)
    (hHead : CmdHead M false (streamRaw M x) (streamTime M g d) W u u) (hne:h≠u) :
    CmdValue M false (streamRaw M x) (streamTime M g d) W (suc M u) h ↔
      CmdValue M false (streamRaw M x) (streamTime M g d) W u h := by
  let BF:=basic_facts M HV (fun _=>W)
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.load u) hu
  have hg:=streamWidth_time M HV (fun _=>W) g d
  exact slot_other_value M HV _ _ _ u h W _ false hSlot (by simp only [opcode];split <;> decide)
    (le_trans BF HV (fun _=>W) _ _ _ hu.1 hg) (le_trans BF HV (fun _=>W) _ _ _ hh.1 hg) hHead hne

theorem actual_put_from_head (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y : M.Num) (hz : strict M z d) (hy : strict M y g)
    (hHead : CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) y) :
    CmdValue M true (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g (.putGate z y))) y ↔
      readAcc M g (streamRaw M x) (streamTime M g d) W z y g := by
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.putGate z y) ⟨hz,hy⟩
  exact actual_put_value M HV g d x I G E X F C W H hx z y hz hy
    (destHead_of_cmd M HV _ _ _ _ W hSlot.shape hHead)

theorem actual_put_other_from_head (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z y h : M.Num) (hz : strict M z d) (hy : strict M y g) (hh : strict M h g)
    (hHead : CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) y) (hne:h≠y) :
    CmdValue M true (streamRaw M x) (streamTime M g d) W (suc M (slotAddr M g (.putGate z y))) h ↔
      CmdValue M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) h := by
  let BF:=basic_facts M HV (fun _=>W)
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.putGate z y) ⟨hz,hy⟩
  have hg:=streamWidth_time M HV (fun _=>W) g d
  exact slot_other_value M HV _ _ _ y h W 7 true hSlot (by decide)
    (le_trans BF HV (fun _=>W) _ _ _ hy.1 hg) (le_trans BF HV (fun _=>W) _ _ _ hh.1 hg) hHead hne

/-- The exact original LocalValueLaws from three source/destination head
    location observations, and all previously proved genuine command effects.
    No circuit value assumption. -/
theorem actual_LocalValueLaws_of_heads (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x)
    (loadHeads : ∀ u,strict M u g→CmdHead M false (streamRaw M x) (streamTime M g d) W u u)
    (putHeads : ∀ z y,strict M z d→strict M y g→CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) y) :
    LocalValueLaws M g d (streamRaw M x) (streamTime M g d) I W := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    exact actual_load_from_head M HV g d x I G E X F C W H hx u hu (loadHeads u hu)
  · intro u h hu hh he
    exact actual_load_other_from_head M HV g d x I G E X F C W H hx u h hu hh (loadHeads u hu) he
  · exact actual_rewindInit M HV g d x I G E X F C W H hx
  · exact actual_layer_source_keep M HV g d x I G E X F C W H hx
  · intro S hS hO hL h hh hne
    classical
    by_cases he : ∃ z y,S=.putGate z y
    · obtain ⟨z,y,rfl⟩:=he
      obtain ⟨hz,hy⟩:=hS
      have hne' : h≠y := by intro e;subst h;exact hne z rfl
      exact actual_put_other_from_head M HV g d x I G E X F C W H hx z y h hz hy hh (putHeads z y hz hy) hne'
    · exact actual_slot_dest_keep_nonput M HV g d x I G E X F C W H hx S hS
        (fun z y eq=>he ⟨z,y,eq⟩) hL h hh
  · intro z y hz hy
    exact actual_put_from_head M HV g d x I G E X F C W H hx z y hz hy (putHeads z y hz hy)
  · exact actual_swap M HV g d x I G E X F C W H hx

theorem actual_LocalReadLaws_of_heads (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x)
    (readHeads : ∀ z y u,strict M z d→strict M y g→strict M u g→
      CmdHead M false (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u) :
    LocalReadLaws M g d (streamRaw M x) (streamTime M g d) G E W := by
  apply actual_LocalReadLaws M HV g d x I G E X F C W H hx
  intro z y u hz hy hu
  have hSlot:=actual_slot_exec M HV g d x I G E X F C W H hx (.readGate z y u) ⟨hz,hy,hu⟩
  exact sourceHead_of_cmd M HV _ _ _ _ W hSlot.shape (readHeads z y u hz hy hu)

/-- End-to-end actual MCVP correctness from the genuine checked B stream
    and the three actual chronological head schedule relations. -/
theorem actual_mcvp_of_heads (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x)
    (loadHeads : ∀ u,strict M u g→CmdHead M false (streamRaw M x) (streamTime M g d) W u u)
    (readHeads : ∀ z y u,strict M z d→strict M y g→strict M u g→
      CmdHead M false (streamRaw M x) (streamTime M g d) W (readIndex M g z y u) u)
    (putHeads : ∀ z y,strict M z d→strict M y g→CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z y)) y) :
    ∃ Y,MCVPView M g d E G I Y := by
  exact mcvp_of_local (basic_facts M HV (fun _=>W)) HV (fun _=>W) g d _ _ I G E W
    (actual_LocalValueLaws_of_heads M HV g d x I G E X F C W H hx loadHeads putHeads)
    (actual_LocalReadLaws_of_heads M HV g d x I G E X F C W H hx readHeads)

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.sourceHead_of_cmd
#print axioms ATGPaperIIIInterpreterSchedule.destHead_of_cmd
#print axioms ATGPaperIIIInterpreterSchedule.slot_other_value
#print axioms ATGPaperIIIInterpreterSchedule.slot_load_value
#print axioms ATGPaperIIIInterpreterSchedule.actual_load_from_head
#print axioms ATGPaperIIIInterpreterSchedule.actual_load_other_from_head
#print axioms ATGPaperIIIInterpreterSchedule.actual_put_from_head
#print axioms ATGPaperIIIInterpreterSchedule.actual_put_other_from_head
#print axioms ATGPaperIIIInterpreterSchedule.actual_LocalValueLaws_of_heads
#print axioms ATGPaperIIIInterpreterSchedule.actual_LocalReadLaws_of_heads
#print axioms ATGPaperIIIInterpreterSchedule.actual_mcvp_of_heads
