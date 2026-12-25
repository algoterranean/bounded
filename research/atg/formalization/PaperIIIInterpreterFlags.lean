import PaperIIIInterpreterLogical
import PaperIIIInterpreterCommandCheckpoint

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

theorem actual_state_unique (M : Model) (HV : Satisfies M V0.Axiom)
    (n T i : M.Num) (W : M.Str) (Shape : LocalShape M (nv M Bq) n T i (BRead M n T W i))
    (c c' : Nat) (hc : c<Bq) (hc' : c'<Bq)
    (h : BState M n T W i c) (h' : BState M n T W i c') : c=c' := by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨v,hv⟩:=Shape.1
  have hb : M.le (nv M c) (suc M (nv M Bq)) := le_suc F _ _ (nv_le F _ _ hc.le)
  have hb' : M.le (nv M c') (suc M (nv M Bq)) := le_suc F _ _ (nv_le F _ _ hc'.le)
  have he:=hv.2 (nv M c) hb
  have he':=hv.2 (nv M c') hb'
  rw [zero_add F HV (fun _=>W)] at he he'
  exact (numeral_eq F _ _).mp ((he.mp h).trans (he'.mp h').symm)

theorem roleCodes_spec (r m a j : Nat) (hr:r<2) (hm:m<2) (ha:a<2) (hj:j<2) :
    state 0 0 r m a∈roleCodes j ↔ r=j := by
  have hR:r=0∨r=1:=by omega
  have hM:m=0∨m=1:=by omega
  have hA:a=0∨a=1:=by omega
  have hJ:j=0∨j=1:=by omega
  rcases hR with rfl|rfl <;> rcases hM with rfl|rfl <;> rcases hA with rfl|rfl <;>
    rcases hJ with rfl|rfl <;> decide

theorem accCodes_spec (r m a : Nat) (hr:r<2) (hm:m<2) (ha:a<2) :
    state 0 0 r m a∈accCodes ↔ a=1 := by
  have hR:r=0∨r=1:=by omega
  have hM:m=0∨m=1:=by omega
  have hA:a=0∨a=1:=by omega
  rcases hR with rfl|rfl <;> rcases hM with rfl|rfl <;> rcases hA with rfl|rfl <;> decide

theorem roleCodes_live (j c : Nat) (hj:j<2) (hc:c∈roleCodes j) : c<Bq := by
  simp only [roleCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> exact state_bound _ _ _ _ _ (by decide) (by decide) hj (by decide) (by decide)

theorem accCodes_live (c : Nat) (hc:c∈accCodes) : c<Bq := by
  simp only [accCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> decide

theorem role_at_state (M : Model) (HV : Satisfies M V0.Axiom) (n T k : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (r m a j : Nat) (hr : r<2) (hm : m<2) (ha : a<2) (hj:j<2)
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a)) :
    CmdRole M n T W k j ↔ r=j := by
  constructor
  · rintro ⟨c,hc,h⟩
    have he:=actual_state_unique M HV n T _ W Shape _ _ (state_bound _ _ _ _ _ (by decide) (by decide) hr hm ha)
      (roleCodes_live _ _ hj hc) H h
    exact (roleCodes_spec _ _ _ _ hr hm ha hj).mp (he.symm ▸ hc)
  · intro he
    exact ⟨state 0 0 r m a,(roleCodes_spec _ _ _ _ hr hm ha hj).mpr he,H⟩

theorem acc_at_state (M : Model) (HV : Satisfies M V0.Axiom) (n T k : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a)) :
    CmdAcc M n T W k ↔ a=1 := by
  constructor
  · rintro ⟨c,hc,h⟩
    have he:=actual_state_unique M HV n T _ W Shape _ _ (state_bound _ _ _ _ _ (by decide) (by decide) hr hm ha)
      (accCodes_live _ hc) H h
    exact (accCodes_spec _ _ _ hr hm ha).mp (he.symm ▸ hc)
  · intro he
    exact ⟨state 0 0 r m a,(accCodes_spec _ _ _ hr hm ha).mpr he,H⟩

theorem value_at_state (M : Model) (HV : Satisfies M V0.Axiom) (n T k h : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (dst : Bool) (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a)) :
    CmdValue M dst n T W k h ↔ CmdCell M n T W k h (if dst then 1-r else r) := by
  unfold CmdValue
  rw [role_at_state M HV n T k W Shape r m a 0 hr hm ha (by decide) H,
    role_at_state M HV n T k W Shape r m a 1 hr hm ha (by decide) H]
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> cases dst <;> simp

theorem cell_at_digit (M : Model) (HV : Satisfies M V0.Axiom) (n T k h : M.Num) (W : M.Str)
    (j t : Nat) (H : BCell M n T W (cmdTime M k) j h (nv M t)) :
    CmdCell M n T W k h j ↔ t=2 := by
  let F:=basic_facts M HV (fun _=>W)
  unfold BCell PairRead BRead at H
  unfold CmdCell CmdRead
  rcases H with ⟨he,h0,h1⟩|⟨he,h0,h1⟩|⟨he,h0,h1⟩
  · have ht:t=0:= (numeral_eq F _ _).mp he
    simp [ht,h0]
  · rw [←nv_one F HV (fun _=>W)] at he
    have ht:t=1:=(numeral_eq F _ _).mp he
    simp [ht,h0]
  · have ht:t=2:=(numeral_eq F _ _).mp he
    simp [ht,h0]

theorem cell_real_digit (M : Model) (HV : Satisfies M V0.Axiom) (n T k h : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (j : Nat) (hj:j<2) (hh:M.le h T) :
    ∃ t<3,BCell M n T W (cmdTime M k) j h (nv M t) ∧ (CmdCell M n T W k h j↔t=2) := by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨a,ha,hA⟩:=(Shape.2.2.1 (nv M j) (nv_strict F _ _ hj)).2 h hh
  obtain ⟨t,ht,rfl⟩:=numeral_exhaust F a 2 ha
  exact ⟨t,by omega,hA,cell_at_digit M HV n T k h W j t hA⟩

#print axioms actual_state_unique
#print axioms roleCodes_spec
#print axioms accCodes_spec
#print axioms role_at_state
#print axioms acc_at_state
#print axioms value_at_state
#print axioms cell_at_digit
#print axioms cell_real_digit
end ATGPaperIIIInterpreterSchedule
