import Std

namespace G1331

abbrev BMat (n : Nat) := Fin (n+1) → Fin (n+1) → Bool

def outer {n : Nat} (v : Fin (n+1) → Bool) : BMat n := fun i j => v i && v j

def firstCol {n : Nat} (X : BMat n) : Fin (n+1) → Bool := fun i => X i 0

def NormalRankOne {n : Nat} (X : BMat n) : Prop :=
  X 0 0 = true ∧ (∀ i j, X i j = X j i) ∧
  ∀ i j, X i j = (X i 0 && X 0 j)

theorem normalized_decode {n : Nat} {X : BMat n} (h : NormalRankOne X) :
    firstCol X 0 = true ∧ X = outer (firstCol X) := by
  constructor
  · exact h.1
  · funext i j
    exact (h.2.2 i j).trans (by rw [h.2.1 0 j]; rfl)

theorem normalized_outer {n : Nat} (v : Fin (n+1) → Bool) (h : v 0 = true) :
    NormalRankOne (outer v) ∧ firstCol (outer v) = v := by
  constructor
  · constructor
    · simp [outer,h]
    · constructor
      · intro i j
        exact Bool.and_comm _ _
      · intro i j
        simp [outer,h]
  · funext i
    simp [firstCol,outer,h]

theorem or_as_affine_rank1 (a b : Bool) :
    (a || b) = Bool.xor (Bool.xor a b) (a && b) := by
  cases a <;> cases b <;> decide

theorem and_gate_slice {n : Nat} (v : Fin (n+1) → Bool) (h : v 0 = true)
    (a b z : Fin (n+1)) :
    Bool.xor (outer v 0 z) (outer v a b) = false ↔ v z = (v a && v b) := by
  simp [outer,h]

theorem or_gate_slice {n : Nat} (v : Fin (n+1) → Bool) (h : v 0 = true)
    (a b z : Fin (n+1)) :
    Bool.xor (outer v 0 z) (Bool.xor (Bool.xor (outer v 0 a) (outer v 0 b)) (outer v a b)) = false
      ↔ v z = (v a || v b) := by
  simp [outer,h]
  cases hz : v z <;> cases ha : v a <;> cases hb : v b <;> decide

#print axioms normalized_decode
#print axioms normalized_outer
#print axioms or_as_affine_rank1
#print axioms and_gate_slice
#print axioms or_gate_slice
end G1331
