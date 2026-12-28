import Std
namespace Z1476

theorem idempotence_from_selector {A : Type} (M : A → A → A → A)
    (mul : A → A → A) (zero b : A)
    (zeroBranch : ∀ x y, M x y zero = mul x y)
    (diag : M b b zero = b) : mul b b = b := by
  rw [←zeroBranch b b]
  exact diag

theorem selector_mix_forces_commutation {A : Type} (M : A → A → A → A)
    (mul : A → A → A) (zero one b c : A)
    (zeroBranch : ∀ x y, M x y zero = mul x y)
    (diag : ∀ x y, M x y y = y)
    (unitBranch : ∀ x, M x one zero = x)
    (mix : M b (M c one zero) (M c zero zero) =
        M (M b c c) (M b one zero) (M b zero zero)) :
    mul b c = mul c b := by
  simpa only [unitBranch,diag,zeroBranch] using mix

theorem not_mix_forces_complement {A : Type} (M : A → A → A → A)
    (neg comp : A → A) (zero one b : A)
    (negOne : neg one = zero) (negZero : neg zero = one)
    (unitBranch : M b one zero = b)
    (compBranch : M b zero one = comp b)
    (mix : M b (neg one) (neg zero) = neg (M b one zero)) :
    neg b = comp b := by
  rw [negOne,negZero,unitBranch,compBranch] at mix
  exact mix.symm

theorem mixed_two_copy_dimension (a b : Nat) :
    (a+b)*(a+b) = a*a+b*b+2*(a*b) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a, Nat.two_mul]
  omega

theorem mixed_two_copy_nonzero (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a*a+b*b < (a+b)*(a+b) := by
  rw [mixed_two_copy_dimension]
  have h := Nat.mul_pos ha hb
  omega

#print axioms idempotence_from_selector
#print axioms selector_mix_forces_commutation
#print axioms not_mix_forces_complement
#print axioms mixed_two_copy_dimension
#print axioms mixed_two_copy_nonzero
end Z1476
