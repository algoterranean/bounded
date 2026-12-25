import PaperIIIInterpreterFlags

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open PaperI.Native PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def scanned (j u v : Nat) := if j=0 then u else v

theorem action_copy_cell (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (j u v : Nat) (hj:j<2) (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (row : Row) (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v row)
    (hwrite : row.actions.getD j 0=scanned j u v) :
    CmdCell M n T W (suc M k) h j ↔ CmdCell M n T W k h j := by
  have readj : ∃ p,M.le p T ∧ BHead M n T W (cmdTime M k) j p ∧
      BCell M n T W (cmdTime M k) j p (nv M (scanned j u v)) := by
    have hj':j=0∨j=1:=by omega
    rcases hj' with rfl|rfl
    · exact A.1
    · exact A.2.1
  obtain ⟨p,hp,hhead,hcell⟩:=readj
  obtain ⟨q,hq,hhead',q',hq',hheadNew,hmove,hWork⟩:=A.2.2 j hj
  have he:=head_unique M HV n T _ W Shape j hj p q hp hq hhead hhead'
  subst p
  by_cases hqeq:h=q
  · subst h
    have hnew: BCell M n T W (cmdTime M (suc M k)) j q (nv M (scanned j u v)) := by
      rw [←hwrite];exact ((hWork q hq).1 rfl)
    exact (cell_at_digit M HV n T _ _ W _ _ hnew).trans (cell_at_digit M HV n T _ _ W _ _ hcell).symm
  · obtain ⟨t,_,hOld,hOld'⟩:=cell_real_digit M HV n T k h W Shape j hj hh
    have hnew:=((hWork h hh).2 hqeq (nv M t)).mp hOld
    exact (cell_at_digit M HV n T _ _ W _ _ hnew).trans hOld'.symm

theorem action_write_head (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k p : M.Num) (W : M.Str) (j u v : Nat) (hj:j<2) (hp:M.le p T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (row : Row) (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v row)
    (hhead:BHead M n T W (cmdTime M k) j p) :
    CmdCell M n T W (suc M k) p j ↔ row.actions.getD j 0=2 := by
  obtain ⟨q,hq,hhead',q',hq',hheadNew,hmove,hWork⟩:=A.2.2 j hj
  have he:=head_unique M HV n T _ W Shape j hj p q hp hq hhead hhead'
  subst q
  exact cell_at_digit M HV n T _ _ W _ _ ((hWork p hp).1 rfl)

theorem action_other_cell (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k p h : M.Num) (W : M.Str) (j u v : Nat) (hj:j<2) (hp:M.le p T) (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (row : Row) (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v row)
    (hhead:BHead M n T W (cmdTime M k) j p) (hne:h≠p) :
    CmdCell M n T W (suc M k) h j ↔ CmdCell M n T W k h j := by
  obtain ⟨q,hq,hhead',q',hq',hheadNew,hmove,hWork⟩:=A.2.2 j hj
  have he:=head_unique M HV n T _ W Shape j hj p q hp hq hhead hhead'
  subst q
  obtain ⟨t,_,hOld,hOld'⟩:=cell_real_digit M HV n T k h W Shape j hj hh
  have hnew:=((hWork h hh).2 hne (nv M t)).mp hOld
  exact (cell_at_digit M HV n T _ _ W _ _ hnew).trans hOld'.symm

def roleNext (o r : Nat) := if o=9 then 1-r else r
def modeNext (o m : Nat) := if o=3 then 1 else if o=4 then 0 else m
def accNext (o r m a u v : Nat) :=
  if o=3 then 0 else if o=4 then 1 else if o=6 then foldBit m a (tritBit (scanned r u v)) else a

theorem command_dest_exact (o r m a u v : Nat) :
    (command o r m a u v).dest=state 0 0 (roleNext o r) (modeNext o m) (accNext o r m a u v) := rfl

theorem flags_bounds (o r m a u v : Nat) (hr:r<2) (hm:m<2) (ha:a<2) :
    roleNext o r<2 ∧ modeNext o m<2 ∧ accNext o r m a u v<2 := by
  have hF:foldBit m a (tritBit (scanned r u v))<2 := by
    unfold foldBit tritBit
    split <;> split <;> (try simp only [Nat.mul_zero,Nat.mul_one]) <;> omega
  constructor
  · unfold roleNext; split <;> omega
  constructor
  · unfold modeNext; split <;> first | omega | (split <;> omega)
  · unfold accNext; split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem source_write_copy (o r m a u v : Nat) (hr:r<2) (ho:2≤o) :
    (command o r m a u v).actions.getD r 0=scanned r u v := by
  have hR:r=0∨r=1:=by omega
  have hO:¬o<2:=by omega
  rcases hR with rfl|rfl <;> simp [command,hO,scanned]

theorem dest_write_copy (o r m a u v : Nat) (hr:r<2) (ho:o≠7) :
    (command o r m a u v).actions.getD (1-r) 0=scanned (1-r) u v := by
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> simp [command,ho,scanned]

theorem command_source_keep (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (o r m a u v : Nat) (hr:r<2) (hm:m<2) (ha:a<2)
    (ho:2≤o) (hswap:o≠9) (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (Shape' : LocalShape M (nv M Bq) n T (cmdTime M (suc M k)) (BRead M n T W (cmdTime M (suc M k))))
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a))
    (H' : BState M n T W (cmdTime M (suc M k)) (command o r m a u v).dest)
    (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v (command o r m a u v)) :
    CmdValue M false n T W (suc M k) h ↔ CmdValue M false n T W k h := by
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at H'
  rw [value_at_state M HV n T _ h W Shape' false _ _ _ hr' hm' ha' H',
    value_at_state M HV n T _ h W Shape false _ _ _ hr hm ha H]
  simp only [Bool.false_eq_true,if_false,roleNext,hswap] 
  exact action_copy_cell M HV n T k h W r u v hr hh Shape _ A (source_write_copy _ _ _ _ _ _ hr ho)

theorem command_dest_keep (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (o r m a u v : Nat) (hr:r<2) (hm:m<2) (ha:a<2)
    (ho:o≠7) (hswap:o≠9) (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (Shape' : LocalShape M (nv M Bq) n T (cmdTime M (suc M k)) (BRead M n T W (cmdTime M (suc M k))))
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a))
    (H' : BState M n T W (cmdTime M (suc M k)) (command o r m a u v).dest)
    (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v (command o r m a u v)) :
    CmdValue M true n T W (suc M k) h ↔ CmdValue M true n T W k h := by
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at H'
  rw [value_at_state M HV n T _ h W Shape' true _ _ _ hr' hm' ha' H',
    value_at_state M HV n T _ h W Shape true _ _ _ hr hm ha H]
  simp only [if_true,roleNext,hswap]
  exact action_copy_cell M HV n T k h W (1-r) u v (by omega) hh Shape _ A (dest_write_copy _ _ _ _ _ _ hr ho)

theorem command_swap_value (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (r m a u v : Nat) (hr:r<2) (hm:m<2) (ha:a<2)
    (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (Shape' : LocalShape M (nv M Bq) n T (cmdTime M (suc M k)) (BRead M n T W (cmdTime M (suc M k))))
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a))
    (H' : BState M n T W (cmdTime M (suc M k)) (command 9 r m a u v).dest)
    (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v (command 9 r m a u v)) :
    CmdValue M false n T W (suc M k) h ↔ CmdValue M true n T W k h := by
  obtain ⟨hr',hm',ha'⟩:=flags_bounds 9 r m a u v hr hm ha
  rw [command_dest_exact] at H'
  rw [value_at_state M HV n T _ h W Shape' false _ _ _ hr' hm' ha' H',
    value_at_state M HV n T _ h W Shape true _ _ _ hr hm ha H]
  simp only [if_true,Bool.false_eq_true,if_false,roleNext]
  exact action_copy_cell M HV n T k h W (1-r) u v (by omega) hh Shape _ A (dest_write_copy _ _ _ _ _ _ hr (by decide))

#print axioms action_copy_cell
#print axioms action_write_head
#print axioms action_other_cell
#print axioms command_dest_exact
#print axioms flags_bounds
#print axioms source_write_copy
#print axioms dest_write_copy
#print axioms command_source_keep
#print axioms command_dest_keep
#print axioms command_swap_value
end ATGPaperIIIInterpreterSchedule
