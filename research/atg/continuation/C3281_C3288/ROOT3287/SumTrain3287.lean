import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Root3287
open scoped BigOperators
variable {R : Type} [CommSemiring R]
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Entrywise identity for multiplying two triple Kronecker matrices. -/
theorem tripleContract (a d : I → R) (b e : J → R) (c f : K → R) :
    (∑ i:I, ∑ j:J, ∑ k:K, (a i * b j * c k) * (d i * e j * f k)) =
      (∑ i:I, a i*d i) * (∑ j:J, b j*e j) * (∑ k:K, c k*f k) := by
  classical
  calc
    _ = ∑ i:I, ∑ j:J, (a i*d i*(b j*e j)) * (∑ k:K, c k*f k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl
    _ = ∑ i:I, (a i*d i*(∑ j:J, b j*e j))*(∑ k:K,c k*f k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]

/-- The local term-digit sum can be moved across a matrix multiplication.
    This is the algebraic step for weighted matrix-product CP contraction. -/
theorem two_term_layers (x : I → L → R) (y : L → J → R) :
    (∑ t:I, ∑ u:J, ∑ h:L, x t h * y h u) =
      ∑ h:L, (∑ t:I, x t h) * (∑ u:J, y h u) := by
  classical
  calc
    _ = ∑ t:I, ∑ h:L, ∑ u:J, x t h * y h u := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_comm
    _ = ∑ h:L, ∑ t:I, ∑ u:J, x t h * y h u := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- A two-layer scalar special case: summing over the complete Cartesian
    term-index word factors, without enumerating the whole power. -/
theorem wordProduct (a : I→R) (b : J→R) :
    (∑ i:I, ∑ j:J, a i*b j) = (∑ i:I,a i)*(∑ j:J,b j) := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

#print axioms tripleContract
#print axioms two_term_layers
#print axioms wordProduct
end Root3287

namespace Root3287
/-- Existential witness transport suffices when actual body maps are
    independent of the witness field. This is the logical kernel for U_b,
    NOT a claim of a universal-open FP decoder. -/
theorem bounded_witness_transport
    {X Y WX WY B C : Type}
    (f : X→Y) (default : WY)
    (vx : X→WX→Prop) (vy : Y→WY→Prop)
    (byes : B→Bool) (cyes : C→Bool)
    (bodyY : Y→B→Prop) (bodyX : X→C→Prop)
    (mapBody : X→B→C)
    (up : ∀ x w, vx x w → ∃ v, vy (f x) v)
    (down : ∀ x v, vy (f x) v → ∃ w, vx x w)
    (mapper : ∀ x b, bodyY (f x) b → bodyX x (mapBody x b) ∧ cyes (mapBody x b) = byes b)
    (solve : ∀ y v, ∃ b, bodyY y b ∧
      ((byes b=true ∧ ∃ v', vy y v') ∨ (byes b=false ∧ ¬vy y v))) :
    ∀ x w, ∃ c, bodyX x c ∧
      ((cyes c=true ∧ ∃ w', vx x w') ∨ (cyes c=false ∧ ¬vx x w)) := by
  classical
  intro x w
  by_cases h : vx x w
  · obtain ⟨v,hv⟩ := up x w h
    obtain ⟨b,hb,hs⟩ := solve (f x) v
    obtain ⟨hc,he⟩ := mapper x b hb
    refine ⟨mapBody x b,hc,?_⟩
    rcases hs with ⟨ht,v',hv'⟩ | ⟨_,hn⟩
    · exact Or.inl ⟨he.trans ht, down x v' hv'⟩
    · exact False.elim (hn hv)
  · obtain ⟨b,hb,hs⟩ := solve (f x) default
    obtain ⟨hc,he⟩ := mapper x b hb
    refine ⟨mapBody x b,hc,?_⟩
    rcases hs with ⟨ht,v',hv'⟩ | ⟨hf,_⟩
    · exact Or.inl ⟨he.trans ht,down x v' hv'⟩
    · exact Or.inr ⟨he.trans hf,h⟩
#print axioms bounded_witness_transport
end Root3287

namespace Root3287
/-- A nonzero base entry used in every layer pins the other factors;
    replacing the middle digit reads the given local factor. -/
theorem anchor_local (pre post : List Bool) (h : (pre ++ [true] ++ post).all id = true)
    (b:Bool) : (pre ++ [b] ++ post).all id = b := by
  cases b <;> simp_all [List.all_append]
#print axioms anchor_local
end Root3287
