import PaperIIIInterpreterChronology

namespace ATGPaperIIIInterpreterCheckpoint
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIIGenericScanBlock ATGPaperIIINativeSelector ATGPaperIIINativeRuleLookup ATGPaperIIINativePlan
open ATGPaperIIINativeCheckerLive ATGPaperIIIInterpreterLive ATGPaperIIIInterpreterCode
open ATGPaperIIIInterpreterRuleStep ATGPaperIIIInterpreterInstruction ATGPaperIIIInterpreterMemory
open ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterHost ATGPaperIIIInterpreterGrant
set_option linter.unusedSimpArgs false

/-- Actual command work action between two supplied checkpoint rows.
    Reads at old physical heads, movement, overwrite and unchanged
    trits all refer to the same actual original W. -/
def WorkAction (M : Model) (n T : M.Num) (W : M.Str) (i i' : M.Num) (u v : Nat) (row : Row) : Prop :=
  (∃ h,M.le h T ∧ BHead M n T W i 0 h ∧ BCell M n T W i 0 h (nv M u)) ∧
  (∃ h,M.le h T ∧ BHead M n T W i 1 h ∧ BCell M n T W i 1 h (nv M v)) ∧
  ∀ j : Nat,j<2→∃ h,M.le h T ∧ BHead M n T W i j h ∧
    ∃ h',M.le h' T ∧ BHead M n T W i' j h' ∧
      Move M h h' (nv M (row.actions.getD (3+j) 0)) ∧
      ∀ x,M.le x T→
        (x=h→BCell M n T W i' j x (nv M (row.actions.getD j 0))) ∧
        (x≠h→∀ a,BCell M n T W i j x a ↔ BCell M n T W i' j x a)

theorem transfer_work_action (M : Model) (HV : Satisfies M V0.Axiom) (n T i t : M.Num)
    (W F : M.Str) (a u v : Nat) (row : Row)
    (H : SameWork M n T W i t)
    (RS : RuleStep M (nv M Bq) (nv M (width Bq)) n T t F W a u v row) :
    WorkAction M n T W i (suc M t) u v row := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨h,hh,ho,hs,⟨h0,hh0,H0,R0⟩,⟨h1,hh1,H1,R1⟩,hd,hI,hW,hO⟩:=RS
  have H1' : BHead M n T W t 1 h1 := by
    unfold BHead;rw [nv_one BF HV (fun _=>W)];exact H1
  have R1' : BCell M n T W t 1 h1 (nv M v) := by
    unfold BCell;rw [nv_one BF HV (fun _=>W)];exact R1
  refine ⟨⟨h0,hh0,((H 0 (by decide)).1 h0 hh0).mpr H0,((H 0 (by decide)).2 h0 hh0 _).mpr R0⟩,
    ⟨h1,hh1,((H 1 (by decide)).1 h1 hh1).mpr H1',((H 1 (by decide)).2 h1 hh1 _).mpr R1'⟩,?_⟩
  intro j hj
  obtain ⟨w,hw,hOld,w',hw',hNew,hMove,hCell⟩:=hW j hj
  refine ⟨w,hw,((H j hj).1 w hw).mpr hOld,w',hw',hNew,hMove,?_⟩
  intro x hx
  refine ⟨(hCell x hx).1,?_⟩
  intro he tr
  have hBits := (hCell x hx).2 he
  exact ((H j hj).2 x hx tr).trans (pair_transport M _ _ _ tr hBits.1 hBits.2)

noncomputable def opcodeAt (M : Model) (F : M.Str) (j : M.Num) :=
  8*sensorBit (commandBits M F j) 5+4*sensorBit (commandBits M F j) 29+
  2*sensorBit (commandBits M F j) 53+sensorBit (commandBits M F j) 77

theorem command_input_right (o r m a u v : Nat) :
    (command o r m a u v).actions.getD 2 0=2 := rfl

/-- Actual 96-step command execution, including all hidden physical work
    cells, from the given checkpoint to its genuine next checkpoint. -/
theorem B_command_checkpoint (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (V : BView M n T E W F) (j J : M.Num) (hj : strict M j J)
    (hn : M.le (M.mul (nv M 96) J) n) (hT : M.le (suc M (M.mul (nv M 96) J)) T)
    (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BCheckpoint M n T W (commandTime M j 0) (state 0 0 r m a)) :
    ∃ u v : Nat,u<3 ∧ v<3 ∧
      BCheckpoint M n T W (commandTime M j 96) (command (opcodeAt M F j) r m a u v).dest ∧
      WorkAction M n T W (commandTime M j 0) (commandTime M j 96) u v (command (opcodeAt M F j) r m a u v) := by
  obtain ⟨hC,hWork⟩:=before_commit M HV n T E W F V j J hj hn hT r m a hr hm ha H 95 (by decide)
  obtain ⟨hz,hi⟩:=command_bounds M HV (strings E W F) j J n T hj hn hT 95 (by decide)
  let c:=state 95 (buffer (commandBits M F j) 95) r m a
  have hc := state_bound 95 (buffer (commandBits M F j) 95) r m a (by decide) (buffer_bound _ _) hr hm ha
  obtain ⟨u,v,hu,hv,RS⟩:=B_data_rule M HV n T E W F V (rawCommand M j 95) hz hi c hc hC
  have hrow := phase_commit_step (commandBits M F j) r m a u v hr hm ha
  change BRow c (if readBit M F (rawCommand M j 95) then 2 else 1) u v=command (opcodeAt M F j) r m a u v at hrow
  rw [hrow] at RS
  have hC' := rule_checkpoint M HV n T W F (rawCommand M j 95) hz hi (V.shape _ hi.1)
    c _ u v hC _ RS (command_input_right _ _ _ _ _ _)
  have hWork' := transfer_work_action M HV n T (commandTime M j 0) (commandTime M j 95) W F _ u v _ hWork RS
  have he := command_time_next M HV (strings E W F) j 95
  change commandTime M j 96 = suc M (commandTime M j 95) at he
  rw [he]
  exact ⟨u,v,hu,hv,hC',hWork'⟩

theorem command_time_zero (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) :
    commandTime M j 0=suc M (M.mul (nv M 96) j) := by
  let BF:=basic_facts M HV s
  unfold commandTime rawCommand
  change suc M (M.add (M.mul (nv M 96) j) M.zero)=_
  rw [BF.B3]

theorem command_time_end (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) :
    commandTime M j 96=commandTime M (suc M j) 0 := by
  let BF:=basic_facts M HV s
  unfold commandTime rawCommand
  change _=suc M (M.add (M.mul (nv M 96) (suc M j)) M.zero)
  rw [BF.B3,BF.B6]

end ATGPaperIIIInterpreterCheckpoint
#print axioms ATGPaperIIIInterpreterCheckpoint.transfer_work_action
#print axioms ATGPaperIIIInterpreterCheckpoint.command_input_right
#print axioms ATGPaperIIIInterpreterCheckpoint.B_command_checkpoint
#print axioms ATGPaperIIIInterpreterCheckpoint.command_time_zero
#print axioms ATGPaperIIIInterpreterCheckpoint.command_time_end
