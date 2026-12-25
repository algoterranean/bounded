import PaperIVSeries1082WordMulFormula
namespace ATG.PaperIVSeries1082.Word
open ATG.TwoSorted PaperI.NativeFormula

theorem mul_rows_sound (k x y a p c : Nat) (W : List Bool)
    (h : MulRowsLocal k x y a p c W) :
    value (2*k) (readRow (2*k) (a+k) W) =
      value k (readRow (2*k) x W)*value k (readRow (2*k) y W) := by
  let X:=readRow (2*k) x W
  let Y:=readRow (2*k) y W
  let A:=fun i=>readRow (2*k) (a+i) W
  let C:=fun i=>readRow (2*k) (c+i) W
  have hm : MulLocal k X Y A C := by
    refine ⟨by simpa [A] using h.1,?_⟩
    intro i hi
    obtain ⟨hp,h0,hk,ha⟩:=h.2 i hi
    refine ⟨h0,hk,?_⟩
    intro j hj
    have hh:=ha j hj
    rw [hp j hj] at hh
    exact hh
  exact mul_local_sound k X Y A C hm

theorem mul_formula_sound (k x y a p c : Nat) (W : List Bool)
    (h : Eval listModel (mulEnv k x y a p c) (fun _=>W) mulFormula) :
    value (2*k) (readRow (2*k) (a+k) W) =
      value k (readRow (2*k) x W)*value k (readRow (2*k) y W) :=
  mul_rows_sound _ _ _ _ _ _ _ ((mul_formula_exact _ _ _ _ _ _ _).mp h)

def mulRow (k : Nat) (x y : Nat→Bool) (r j : Nat) : Bool :=
  if r=0 then x j else if r=1 then y j
  else if r<k+3 then mulAcc k x y (r-2) j
  else if r<2*k+3 then partialRow k (r-(k+3)) x y j
  else mulCarry k x y (r-(2*k+3)) j

def mulPack (k : Nat) (x y : Nat→Bool) : List Bool :=
  (List.ofFn fun j : Fin ((3*k+3)*(2*k+1)) =>
    mulRow k x y (j.val/(2*k+1)) (j.val%(2*k+1)))++[true]

theorem mulPack_length (k : Nat) (x y : Nat→Bool) :
    (mulPack k x y).length=(3*k+3)*(2*k+1)+1 := by simp only [mulPack,List.length_append,List.length_ofFn,List.length_singleton]
theorem mulPack_canon (k : Nat) (x y : Nat→Bool) :
    ATG.CanonicalStrings.Canon (mulPack k x y) := by right; simp only [mulPack,List.getLast?_append,List.getLast?_singleton,Option.some_or]
theorem mulPack_read (k : Nat) (x y : Nat→Bool) (r j : Nat)
    (hr:r<3*k+3) (hj:j≤2*k) :
    readRow (2*k) r (mulPack k x y) j=mulRow k x y r j := by
  have hb : r*(2*k+1)+j<(3*k+3)*(2*k+1) := by
    have h := Nat.mul_le_mul_right (2*k+1) (by omega : r+1≤3*k+3)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  unfold readRow mulPack
  rw [List.getD_append _ _ _ _ (by simpa using hb)]
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hb,Option.getD_some]
  simp only [Nat.mul_comm r (2*k+1),Nat.mul_add_div (by omega : 0<2*k+1),
    Nat.div_eq_of_lt (by omega : j<2*k+1),Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : j<2*k+1)]


theorem mulPack_valid (k : Nat) (x y : Nat→Bool) :
    MulRowsLocal k 0 1 2 (k+3) (2*k+3) (mulPack k x y) := by
  let W:=mulPack k x y
  have hx (j : Nat) (hj:j≤2*k) : readRow (2*k) 0 W j=x j := by
    rw [mulPack_read _ _ _ _ _ (by omega) hj]
    simp [mulRow]
  have hy (j : Nat) (hj:j≤2*k) : readRow (2*k) 1 W j=y j := by
    rw [mulPack_read _ _ _ _ _ (by omega) hj]
    simp [mulRow]
  have ha (i j : Nat) (hi:i≤k) (hj:j≤2*k) :
      readRow (2*k) (2+i) W j=mulAcc k x y i j := by
    rw [mulPack_read _ _ _ _ _ (by omega) hj]
    simp [mulRow,show 2+i≠0 by omega,show 2+i≠1 by omega,
      show 2+i<k+3 by omega,Nat.add_sub_cancel_left]
  have hp (i j : Nat) (hi:i<k) (hj:j≤2*k) :
      readRow (2*k) (k+3+i) W j=partialRow k i x y j := by
    rw [mulPack_read _ _ _ _ _ (by omega) hj]
    simp [mulRow,show k+3+i≠0 by omega,show k+3+i≠1 by omega,
      show ¬k+3+i<k+3 by omega,show k+3+i<2*k+3 by omega,Nat.add_sub_cancel_left]
  have hc (i j : Nat) (hi:i<k) (hj:j≤2*k) :
      readRow (2*k) (2*k+3+i) W j=mulCarry k x y i j := by
    rw [mulPack_read _ _ _ _ _ (by omega) hj]
    simp [mulRow,show 2*k+3+i≠0 by omega,show 2*k+3+i≠1 by omega,
      show ¬2*k+3+i<k+3 by omega,show ¬2*k+3+i<2*k+3 by omega,Nat.add_sub_cancel_left]
  have H:=mul_local_complete k x y
  refine ⟨?_,?_⟩
  · intro j hj
    have hh:=ha 0 j (by omega) hj.le
    simpa using hh.trans (H.1 j hj)
  · intro i hi
    obtain ⟨h0,hk,hr⟩:=H.2 i hi
    refine ⟨?_,(hc i 0 hi (by omega)).trans h0,(hc i (2*k) hi le_rfl).trans hk,?_⟩
    · intro j hj
      rw [hp i j hi hj.le]
      unfold partialRow shifted padded
      rw [hy i (by omega)]
      split
      · split
        · rw [hx (j-i) (by omega)]
        · rfl
      · rfl
    · intro j hj
      rw [ha (i+1) j (by omega) hj.le,hc i (j+1) hi (by omega),
        ha i j hi.le hj.le,hp i j hi hj.le,hc i j hi hj.le]
      exact hr j hj

theorem mul_packed_formula (k : Nat) (x y : Nat→Bool) :
    Eval listModel (mulEnv k 0 1 2 (k+3) (2*k+3)) (fun _=>mulPack k x y) mulFormula :=
  (mul_formula_exact _ _ _ _ _ _ _).mpr (mulPack_valid _ _ _)

#print axioms mul_rows_sound
#print axioms mul_formula_sound
#print axioms mulPack_length
#print axioms mulPack_canon
#print axioms mulPack_read
#print axioms mulPack_valid
#print axioms mul_packed_formula
end ATG.PaperIVSeries1082.Word
