import Std
namespace ATG.Pad3170

-- Equalize (n,n,c) with a matrix unit core of rank equal to one mode.
theorem pad_row_shape (n c : Nat) (h:n<c) :
    n+(c-n+1)=c+1 := by omega

theorem pad_slice_shape (n c : Nat) (h:c<n) :
    n+(n-c+1)=c+(2*(n-c)+1) := by omega

theorem matrix_unit_capacity (g : Nat) :
    2*g+1≤(g+1)*(g+1) := by
  rw [Nat.mul_succ]
  have hh := Nat.mul_le_mul_right g (show 1≤g+1 by omega)
  simp only [Nat.one_mul] at hh
  omega

theorem equalize_row_defect (n c k : Nat) (h:n<c) (hk:c≤k) :
    (k+(c-n+1))-(c+1)=k-n := by omega

theorem equalize_slice_defect (n c k : Nat) (h:c<n) (hk:n≤k) :
    (k+(2*(n-c)+1))-(n+(n-c+1))=k-c := by omega

theorem equalized_defect (n c k : Nat) (hk:max n c≤k) :
    (if n<c then (k+(c-n+1))-(c+1)
     else if c<n then (k+(2*(n-c)+1))-(n+(n-c+1)) else k-n)
      = max (k-n) (k-c) := by
  split
  · rename_i h
    rw [equalize_row_defect n c k h (Nat.le_trans (Nat.le_max_right _ _) hk)]
    apply Eq.symm
    apply Nat.max_eq_left
    omega
  · rename_i h
    split
    · rename_i hc
      rw [equalize_slice_defect n c k hc (Nat.le_trans (Nat.le_max_left _ _) hk)]
      apply Eq.symm
      apply Nat.max_eq_right
      omega
    · rename_i hc
      have hnc:n=c:=by omega
      simp [hnc]

-- Diagonal padding at preserved rank threshold: exact absolute defect.
theorem diagonal_defect (k r p : Nat) : k+p-(r+p)=k-r := by omega

theorem integer_relative_bound (δ k B : Nat) (h:δ≤k) :
    δ^B≤k+k^B := by
  exact Nat.le_trans (Nat.pow_le_pow_left h B) (Nat.le_add_left _ _)

#print axioms pad_row_shape
#print axioms pad_slice_shape
#print axioms matrix_unit_capacity
#print axioms equalize_row_defect
#print axioms equalize_slice_defect
#print axioms equalized_defect
#print axioms diagonal_defect
#print axioms integer_relative_bound
end ATG.Pad3170
