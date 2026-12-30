import Actual2716
namespace ATG.G2716.Readout
open ATG.G2716 ATG.G2716.Native ATG.G2708 ATG.BinaryPVFormation

theorem latch_drop (xs:List Bool) (j:Nat):
    latchWord (inputWord xs)/4^j=latchWord (inputWord (xs.drop j)) := by
  induction j generalizing xs with
  | zero=>simp
  | succ j ih=>
    cases xs with
    | nil=>simp [inputWord,latchWord]
    | cons b bs=>
      rw [inputWord,latchStep,Nat.pow_succ,Nat.mul_comm (4^j) 4,←Nat.div_div_eq_div_mul]
      rw [Nat.mul_add_div (by decide : 0<4)]
      rw [Nat.div_eq_of_lt (update_bound _ _),Nat.add_zero]
      simp only [List.drop_succ_cons]
      exact ih bs

theorem literal_state_at (xs:List Bool) (j:Nat):
    (evalCode latchCode (fun _=>inputWord xs)/4^j)%4=enc (run zero (xs.drop j).reverse) := by
  rw [latchCode_exact,latch_drop,actual_word]
  exact scan_state zero 0 (xs.drop j).reverse (by decide)

-- A block begins at bit address j, with arbitrary already-scanned higher tail.
theorem actual_block_read (xs hi:List Bool) (j k:Nat) (hs:List Bool)
    (h:(xs.drop j).reverse = hi ++ marker k ++ rows k hs):
    (evalCode latchCode (fun _=>inputWord xs)/4^j)%2=(hs.any id).toNat := by
  have hstate:=literal_state_at xs j
  rw [h,List.append_assoc,run_append,block_exact,enc] at hstate
  simp at hstate
  have hb:(hs.any id).toNat≤1:=by cases hs.any id <;> decide
  omega

-- Literal final 3 NAND rows discard all dead data rows and output false.
def nand (a b:Bool):Bool := !(a&&b)
theorem final_three (x:Bool):nand (nand x (nand x x)) (nand x (nand x x))=false := by cases x <;> decide

theorem data_legal (N i:Nat) (h:Bool) (hN:4≤N) : 0<N+i ∧ (if h then 1 else 0)<N+i := by cases h <;> simp <;> omega
theorem marker_legal (N i:Nat) (hN:4≤N) : 0<N+i ∧ 3<N+i := by omega

#print axioms latch_drop
#print axioms literal_state_at
#print axioms actual_block_read
#print axioms final_three
#print axioms data_legal
#print axioms marker_legal
end ATG.G2716.Readout
