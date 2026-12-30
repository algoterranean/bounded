import Std
theorem scanStep (a b c : Nat) (h : a=b*c) (ha : a=1) :
    b=1 ∧ c=1 := by
  rw [ha] at h
  exact ⟨Nat.eq_one_of_mul_eq_one_right h.symm, Nat.eq_one_of_mul_eq_one_left h.symm⟩

theorem seamOne (b x : Nat) (h : b=1) (hx : x=1) : b*x=1 := by simp [h,hx]

theorem modProduct (x y : Nat) (h : x % 6 = y % 6) :
    x % 2 = y % 2 ∧ x % 3 = y % 3 := by omega

theorem eqConflict (a b : Nat) (h : a=b) (ha : a=1) (hb : b=0) : False := by omega
#print axioms scanStep
#print axioms modProduct
