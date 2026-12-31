import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Root3279
open scoped BigOperators
variable {R : Type} [CommSemiring R]
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I]

/-- An explicit dual recovers every first-leg coefficient while keeping the
    other grouped mode fixed. No rank multiplicativity assumption. -/
theorem contract (A : I → P → R) (B : I → J → R) (L : I → J → R)
    (hd : ∀ i u, ∑ y:J, L i y * B u y = if i=u then 1 else 0) (i:I) (x:P) :
    (∑ y:J, L i y * (∑ u:I, A u x * B u y)) = A i x := by
  classical
  calc
    _ = ∑ y:J, ∑ u:I, L i y * (A u x * B u y) := by simp only [Finset.mul_sum]
    _ = ∑ u:I, ∑ y:J, L i y * (A u x * B u y) := Finset.sum_comm
    _ = ∑ u:I, A u x * (∑ y:J, L i y * B u y) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    _ = A i x := by simp [hd, eq_comm]

/-- Equality of the whole tensor with fixed paired factors is exactly
    equality of the first-leg coefficient array. -/
theorem fixed_pair_iff (A C : I → P → R) (B L : I → J → R)
    (hd : ∀ i u, ∑ y:J, L i y * B u y = if i=u then 1 else 0) :
    (∀ x y, (∑ u:I, A u x * B u y) = ∑ u:I, C u x * B u y) ↔ A=C := by
  constructor
  · intro h
    funext i x
    rw [←contract A B L hd i x, ←contract C B L hd i x]
    apply Finset.sum_congr rfl
    intro y _
    rw [h x y]
  · intro h
    subst C
    exact fun _ _ => rfl

/-- Duality under an actual pair of Kronecker copies: nested coordinate
    contraction factors, and orthogonality is preserved. Iterate externally. -/
theorem two_copy (B L : I → J → R)
    (hd : ∀ i u, ∑ y:J, L i y * B u y = if i=u then 1 else 0)
    (i k u v:I) :
    (∑ y:J, ∑ z:J, (L i y * L k z) * (B u y * B v z)) =
      if i=u ∧ k=v then 1 else 0 := by
  classical
  calc
    _ = ∑ y:J, (L i y * B u y) * (∑ z:J, L k z * B v z) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ac_rfl
    _ = (∑ y:J, L i y * B u y) * (∑ z:J, L k z * B v z) := by rw [Finset.sum_mul]
    _ = _ := by
      rw [hd i u, hd k v]
      by_cases h1 : i=u <;> by_cases h2 : k=v <;> simp [h1,h2]

#print axioms contract
#print axioms fixed_pair_iff
#print axioms two_copy
end Root3279

namespace Root3279
/-- A deterministic black-box exact verifier must have queried a flipped
    coordinate; if it omitted one, the two observed arrays coincide. -/
theorem hiddenFlip {I : Type} [DecidableEq I] (a : I → Bool) (queries : List I)
    (x : I) (hx : x ∉ queries) :
    (∀ i ∈ queries, (if i=x then !(a i) else a i) = a i) ∧
      (if x=x then !(a x) else a x) ≠ a x := by
  constructor
  · intro i hi
    have h : i ≠ x := fun e => hx (e ▸ hi)
    simp [h]
  · cases h : a x <;> simp [h]
#print axioms hiddenFlip
end Root3279
