import StandardWords2605
namespace ATG.PAResearch.L2605
open ATG.TwoSorted
open ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
local notation "M" => actual_PA_words S P
set_option maxHeartbeats 1200000

theorem term_eval (n s:Nat→Nat) (t:NTerm):evalTerm M n s t=numEval n s t:=by
  induction t with
  | var i=>rfl
  | zero=>rfl
  | one=>rfl
  | add a b ha hb=>change Nat.add (evalTerm M n s a) (evalTerm M n s b)=_;rw [ha,hb];rfl
  | mul a b ha hb=>change Nat.mul (evalTerm M n s a) (evalTerm M n s b)=_;rw [ha,hb];rfl
  | length i=>exact length_std (s i)

theorem form_eval (n s:Nat→Nat) (p:Formula):formEval n s p=true↔Eval M n s p:=by
  induction p generalizing n with
  | falsum=>simp [formEval,Eval]
  | truth=>simp [formEval,Eval]
  | eq a b=>change (decide (numEval n s a=numEval n s b)=true)↔evalTerm M n s a=evalTerm M n s b
            rw [term_eval,term_eval,decide_eq_true_eq]
  | strEq a b=>
    change (decide (s a=s b)=true)↔s a=s b
    simp
  | le a b=>change (decide (numEval n s a≤numEval n s b)=true)↔leP S (evalTerm M n s a) (evalTerm M n s b)
            rw [term_eval,term_eval,std_le,decide_eq_true_eq]
  | bit a j=>change bitNat (s j) (numEval n s a)=true↔(M).bit (evalTerm M n s a) (s j)
             rw [term_eval];exact (bit_std _ _).symm
  | not p ih=>
    change ((!formEval n s p)=true)↔¬Eval M n s p
    exact (show ((!formEval n s p)=true)↔¬(formEval n s p=true) from by cases formEval n s p <;> simp).trans (not_congr (ih n))
  | and p q ih jh=>change (formEval n s p && formEval n s q)=true↔Eval M n s p∧Eval M n s q
                   rw [Bool.and_eq_true];exact and_congr (ih n) (jh n)
  | or p q ih jh=>change (formEval n s p || formEval n s q)=true↔Eval M n s p∨Eval M n s q
                  rw [Bool.or_eq_true];exact or_congr (ih n) (jh n)
  | implies p q ih jh=>
    change ((!formEval n s p || formEval n s q)=true)↔(Eval M n s p→Eval M n s q)
    rw [Bool.or_eq_true]
    have hn:((!formEval n s p)=true)↔¬(formEval n s p=true):=by cases formEval n s p <;> simp
    exact (or_congr (hn.trans (not_congr (ih n))) (jh n)).trans (by
      classical
      tauto)
  | allLE t p ih=>
    change (List.all (List.range (numEval n s t+1)) (fun i=>formEval (push i n) s p)=true)↔
      ∀x:Nat,leP S x (evalTerm M n s t)→Eval M (push x n) s p
    rw [term_eval,List.all_eq_true]
    constructor
    · intro h x hx
      exact (ih (push x n)).mp (h x (List.mem_range.mpr (Nat.lt_succ_of_le ((std_le _ _).mp hx))))
    · intro h x hx
      exact (ih (push x n)).mpr (h x ((std_le _ _).mpr (Nat.le_of_lt_succ (List.mem_range.mp hx))))
  | someLE t p ih=>
    change (List.any (List.range (numEval n s t+1)) (fun i=>formEval (push i n) s p)=true)↔
      ∃x:Nat,leP S x (evalTerm M n s t)∧Eval M (push x n) s p
    rw [term_eval,List.any_eq_true]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(std_le _ _).mpr (Nat.le_of_lt_succ (List.mem_range.mp hx)),(ih (push x n)).mp h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le ((std_le _ _).mp hx)),(ih (push x n)).mpr h⟩

#print axioms term_eval
#print axioms form_eval
end ATG.PAResearch.L2605
