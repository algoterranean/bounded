import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace ATG.Core2879

-- Constant and linear coefficient of a polynomial product.
def linearMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1, a.1*b.2 + a.2*b.1)

theorem chosenFactor (a : ℤ × ℤ) (h : a.1 = 1) :
    linearMul (0,1) a = (0,1) := by
  simp [linearMul,h]
theorem twoZeros (a b : ℤ × ℤ) (ha : a.1 = 0) (hb : b.1 = 0) :
    linearMul a b = (0,0) := by
  simp [linearMul,ha,hb]

-- A selected valid violation block with a lone free data literal z.
theorem selectedBlock (z : ℤ) (positive : Bool) :
    (if positive then z else 1-z) * (if positive then 1-z else z) =
      z*(1-z) := by
  cases positive <;> simp <;> ring

theorem removeReplica (a : ℕ) (positive : Bool) :
    2 * (if positive then a else 2*a) =
      (if positive then 1 else 2) * (2*a) := by
  cases positive <;> simp <;> ring

-- Exactly one nonzero linear contribution if exactly one factor is z or z(1-z).
def linearProduct : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1,0)
  | a::r => linearMul a (linearProduct r)
theorem constantOne (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, x.1=1) : (linearProduct xs).1=1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [linearProduct,linearMul,h a (by simp),ih (by
      intro x hx; exact h x (by simp [hx]))]

theorem oneCritical (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, x.1=1) :
    linearProduct ((0,1)::xs) = (0,1) :=
  chosenFactor _ (constantOne xs h)

-- Unaffected-copy partition coefficient ratio, after radix extraction.
theorem countRatio (totalA n count : ℕ) (hp : totalA > 0) :
    (totalA*count * 2^n) / (totalA*2^n) = count := by
  rw [show totalA*count*2^n=(totalA*2^n)*count by ring]
  exact Nat.mul_div_cancel_left count (Nat.mul_pos hp (Nat.pow_pos (by omega)))

theorem indexInjective (m a b c d : ℕ) (ha : a < m+1) (hc : c < m+1)
    (eq : a+(m+1)*b=c+(m+1)*d) : a=c ∧ b=d := by
  have mod_eq := congrArg (fun x : ℕ => x % (m+1)) eq
  change (a+(m+1)*b)%(m+1)=(c+(m+1)*d)%(m+1) at mod_eq
  have h₁ : (a+(m+1)*b)%(m+1)=a := by simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h₂ : (c+(m+1)*d)%(m+1)=c := by simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  rw [h₁,h₂] at mod_eq
  subst c
  constructor
  · rfl
  · exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel eq)

#print axioms chosenFactor
#print axioms twoZeros
#print axioms selectedBlock
#print axioms removeReplica
#print axioms constantOne
#print axioms oneCritical
#print axioms countRatio
#print axioms indexInjective
end ATG.Core2879
