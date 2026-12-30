import GeoSISPack1095
import Mathlib.Data.Fintype.Card

/-! Standard mathematical totality for the exact dense modular collision input.
   The use of finite cardinality is ordinary Lean/Mathlib; the corresponding
   weak arithmetic principle is a separately identified first-order axiom. -/
namespace ATG.GeoSISPack1095

theorem packed_collision_exists (q n m : Nat) (A : List (List Nat))
    (h : DenseLegal q n m A) :
    ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m A k = collisionMap q n m A l := by
  let a := 2 ^ (n * bitlen q)
  have ha : 0 < a := Nat.two_pow_pos _
  let f : Fin (2*a) → Fin a :=
    fun k => ⟨collisionMap q n m A k.val, dense_collision_range q n m A h k.val⟩
  have hn : ¬ Function.Injective f := by
    intro hinj
    have hc := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨k,l,he,hne⟩ := Function.not_injective_iff.mp hn
  exact ⟨k.val,l.val,k.isLt,l.isLt,Fin.val_ne_of_ne hne,congrArg Fin.val he⟩

theorem dense_boolean_collision_total (q n m : Nat) (A : List (List Nat))
    (h : DenseLegal q n m A) :
    ∃ x y : List Nat, x.length = m ∧ y.length = m ∧ x ≠ y ∧
      (∀ a ∈ x, a < 2) ∧ (∀ a ∈ y, a < 2) ∧ image q A x = image q A y :=
  exact_collision_instance q n m A h (packed_collision_exists q n m A h)

#print axioms packed_collision_exists
#print axioms dense_boolean_collision_total
end ATG.GeoSISPack1095
