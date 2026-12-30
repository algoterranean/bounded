import Std
namespace L2254

-- Integer coefficient for nonempty affine-flat incidence.
def weight (p : Int) : Nat → Int
  | 0 => 1
  | d+1 => weight p d * (1-p^(d+1))

-- Gaussian coefficient cancellation reduces the scalar identity to
-- this exact telescoping recursion, with no finite-ring division.
def summed (p : Int) : Nat → Int
  | 0 => 1
  | d+1 => p^(d+1)+(1-p^(d+1))*summed p d

theorem affine_sum_one (p : Int) (d : Nat) : summed p d=1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [summed,ih]; omega

theorem weight_step (p : Int) (d : Nat) :
    weight p (d+1)=weight p d*(1-p^(d+1)) := rfl

-- At the defining prime every factor is congruent to one.
theorem defining_congruence (p : Int) (d : Nat) :
    ∃ z : Int, weight p d=1+p*z := by
  induction d with
  | zero => exact ⟨0,by simp [weight]⟩
  | succ d ih =>
    obtain ⟨z,hz⟩:=ih
    refine ⟨z - p^d*(1+p*z),?_⟩
    rw [weight,hz,Int.pow_succ,Int.mul_sub,Int.mul_one,Int.mul_sub,
      ←Int.mul_assoc]
    congr 1 <;> simp [Int.mul_comm] <;> omega

-- A factor at some opposite-place order e divides every later weight.
theorem weight_prefix (p : Int) (a b : Nat) (h : a≤b) :
    weight p a ∣ weight p b := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact Int.dvd_refl _
  | succ b ih =>
    by_cases hab : a≤b
    · exact Int.dvd_trans (ih hab) (by rw [weight]; exact Int.dvd_mul_right _ _)
    · have : a=b+1 := by omega
      subst a
      exact Int.dvd_refl _

theorem opposite_factor (p ell : Int) (e d : Nat) (h : e+1≤d)
    (hdiv : ell ∣ 1-p^(e+1)) : ell ∣ weight p d := by
  have hm : ell ∣ weight p (e+1) := by
    rw [weight,Int.mul_comm]
    exact Int.dvd_mul_of_dvd_left hdiv
  exact Int.dvd_trans hm (weight_prefix p (e+1) d h)

-- The public exposed flat gives extra linear constraints; any
-- accepted repaired witness must satisfy actual unchanged Val.
theorem actual_repair {R C W : Type}
    (Val : R → W → Prop) (rowAffine : R → W → Prop)
    (colAffine : R → C → W → Prop) (others : R → W → Prop)
    (exactness : ∀ r w, rowAffine r w → others r w → Val r w)
    (r : R) (c : C) (w : W)
    (h : rowAffine r w ∧ colAffine r c w ∧ others r w) :
    Val r w := exactness r w h.1 h.2.2

theorem nonempty_factor_condition {R C X : Type}
    (A : R → X → Prop) (B : C → X → Prop)
    (repair : R → C → X → Prop)
    (r : R) (c : C) (w : X)
    (sound : repair r c w → A r w ∧ B c w)
    (h : repair r c w) : ∃ x, A r x ∧ B c x := ⟨w,sound h⟩

#print axioms affine_sum_one
#print axioms weight_step
#print axioms defining_congruence
#print axioms weight_prefix
#print axioms opposite_factor
#print axioms actual_repair
#print axioms nonempty_factor_condition
end L2254
