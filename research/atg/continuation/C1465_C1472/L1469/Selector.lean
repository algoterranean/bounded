import Std

namespace Selector1469
variable {α : Type} (m : α → α → α) (b zero one : α)
variable (diag : ∀ x, m x x = x)
variable (left : ∀ x y z, m (m x y) z = m x z)
variable (right : ∀ x y z, m x (m y z) = m x z)

def thetaOne (x y : α) : Prop := m x y = y
def thetaZero (x y : α) : Prop := m x y = x

include diag left in
theorem thetaOne_equiv : Equivalence (thetaOne m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact diag
  · intro x y h
    change m x y = y at h
    change m y x = x
    have e := left x y x
    rw [h, diag] at e
    exact e
  · intro x y z h₁ h₂
    change m x y = y at h₁
    change m y z = z at h₂
    change m x z = z
    have e := left x y z
    rw [h₁,h₂] at e
    exact e.symm

include diag right in
theorem thetaZero_equiv : Equivalence (thetaZero m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact diag
  · intro x y h
    change m x y = x at h
    change m y x = y
    have e := right y x y
    rw [h, diag] at e
    exact e
  · intro x y z h₁ h₂
    change m x y = x at h₁
    change m y z = y at h₂
    change m x z = x
    have e := right x y z
    rw [h₂,h₁] at e
    exact e.symm

theorem intersection_diagonal (x y : α) (h₁ : thetaOne m x y) (h₀ : thetaZero m x y) : x = y :=
  h₀.symm.trans h₁

theorem binary_compat_one (f : α → α → α)
    (mix : ∀ x y u v, m (f x y) (f u v) = f (m x u) (m y v))
    (x y u v : α) (h₁ : thetaOne m x u) (h₂ : thetaOne m y v) : thetaOne m (f x y) (f u v) := by
  change m (f x y) (f u v) = _
  rw [mix]
  unfold thetaOne at h₁ h₂
  rw [h₁,h₂]

theorem binary_compat_zero (f : α → α → α)
    (mix : ∀ x y u v, m (f x y) (f u v) = f (m x u) (m y v))
    (x y u v : α) (h₁ : thetaZero m x u) (h₂ : thetaZero m y v) : thetaZero m (f x y) (f u v) := by
  change m (f x y) (f u v) = _
  rw [mix]
  unfold thetaZero at h₁ h₂
  rw [h₁,h₂]

theorem purity_of_max_quotient
    (good : (α → α → Prop) → Prop)
    (maximal : ∀ r, good r → ¬ r zero one → ∀ x y, r x y → x = y)
    (g₁ : good (thetaOne m)) (g₀ : good (thetaZero m))
    (hne : zero ≠ one) (hb₁ : m b one = one) (hb₀ : m b zero = b) : b = zero ∨ b = one := by
  classical
  by_cases h₁ : thetaOne m zero one
  · have sep₀ : ¬ thetaZero m zero one := fun h₀ => hne (intersection_diagonal m zero one h₁ h₀)
    exact Or.inl (maximal (thetaZero m) g₀ sep₀ b zero hb₀)
  · exact Or.inr (maximal (thetaOne m) g₁ h₁ b one hb₁)

#print axioms thetaOne_equiv
#print axioms thetaZero_equiv
#print axioms intersection_diagonal
#print axioms binary_compat_one
#print axioms binary_compat_zero
#print axioms purity_of_max_quotient
end Selector1469
