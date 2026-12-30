import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
namespace TagCover2654

/-- A one-hot selected slot constrains its selected hidden coordinate to the
reference. This is the actual degree-one hidden equation used by the compiler. -/
theorem slot_eq {K : Type} [Ring K] {I : Type} [DecidableEq I] (S : Finset I)
    (i : I) (hi : i ∈ S) (sel x : I → K) (a : K)
    (hs : sel i = 1) (hz : ∀ j ∈ S, j ≠ i → sel j = 0)
    (he : ∑ j ∈ S, sel j * (x j-a) = 0) : x i = a := by
  rw [Finset.sum_eq_single i] at he
  · simpa [hs, sub_eq_zero] using he
  · intro b hb hne
    simp [hz b hb hne]
  · exact fun h => (h hi).elim

/-- Every nonreference coordinate is locally obtained from a selected slot. -/
theorem cover_constant {K : Type} [Ring K] {I J : Type} [DecidableEq I]
    (S : J → Finset I) (sel : J → I → K) (x : I → K) (ref : I)
    (he : ∀ j, ∑ i ∈ S j, sel j i * (x i - x ref) = 0)
    (hc : ∀ i, i ≠ ref → ∃ j, i ∈ S j ∧ sel j i = 1 ∧
      ∀ b ∈ S j, b ≠ i → sel j b = 0) : ∀ i, x i = x ref := by
  intro i
  by_cases h : i = ref
  · simp [h]
  · obtain ⟨j, hm, hs, hz⟩ := hc i h
    exact slot_eq (S j) i hm (sel j) x (x ref) hs hz (he j)

abbrev Mixed (n m : Nat) := (Fin (n+1) → ZMod 2) × (Fin (m+1) → ZMod 3)
def ConstantFiber (n m : Nat) : Type := {x : Mixed n m //
  (∀ i, x.1 i = x.1 0) ∧ (∀ i, x.2 i = x.2 0)}

def referenceTag {n m : Nat} (x : ConstantFiber n m) : ZMod 2 × ZMod 3 :=
  (x.val.1 0, x.val.2 0)

theorem reference_injective (n m : Nat) : Function.Injective (@referenceTag n m) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rw [x.property.1 i, y.property.1 i]
    exact congrArg Prod.fst h
  · funext i
    rw [x.property.2 i, y.property.2 i]
    exact congrArg Prod.snd h

noncomputable def constantEquiv (n m : Nat) : ConstantFiber n m ≃ ZMod 2 × ZMod 3 where
  toFun := referenceTag
  invFun := fun z => ⟨(fun _ => z.1, fun _ => z.2), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  left_inv x := reference_injective n m (by rfl)
  right_inv _ := rfl

theorem exact_positive_count (n m : Nat) [Fintype (ConstantFiber n m)] :
    Fintype.card (ConstantFiber n m) = 6 := by
  rw [Fintype.card_congr (constantEquiv n m), Fintype.card_prod, ZMod.card, ZMod.card]

/-- No actual two-place common witness fiber with this reference-tag
injection can have divisor greater than 6. The raw tag stores a bit+trit
in three bits; its actual image has tighter cap 6. -/
theorem actual_tag_image_bound (n m : Nat) {F : Type} [Fintype F]
    (witness : F → ConstantFiber n m) (h : Function.Injective witness) :
    Fintype.card F ≤ 6 := by
  have hh := (reference_injective n m).comp h
  have c := Fintype.card_le_of_injective (referenceTag ∘ witness) hh
  rwa [Fintype.card_prod, ZMod.card, ZMod.card] at c

theorem mixed_cover_empty (n m k j : Nat) {F : Type} [Fintype F]
    (witness : F → ConstantFiber n m) (h : Function.Injective witness)
    (h₂ : 2^k ∣ Fintype.card F) (h₃ : 3^j ∣ Fintype.card F)
    (gap : 6 < 2^k * 3^j) : IsEmpty F := by
  refine ⟨fun f => ?_⟩
  haveI : Nonempty F := ⟨f⟩
  have hc : Nat.Coprime 2 3 := by decide
  have hd := ((hc.pow_left k).pow_right j).mul_dvd_of_dvd_of_dvd h₂ h₃
  exact (not_le_of_gt gap) (le_trans (Nat.le_of_dvd Fintype.card_pos hd)
    (actual_tag_image_bound n m witness h))

#print axioms mixed_cover_empty
#print axioms slot_eq
#print axioms cover_constant
#print axioms reference_injective
#print axioms exact_positive_count
#print axioms actual_tag_image_bound
end TagCover2654
