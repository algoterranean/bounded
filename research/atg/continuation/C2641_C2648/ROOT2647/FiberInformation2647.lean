import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
namespace FiberInformation2647

theorem tag_budget {F : Type} [Fintype F] {B : Nat}
    (tag : F → Fin B) (inj : Function.Injective tag) :
    Fintype.card F ≤ B := by
  simpa using Fintype.card_le_of_injective tag inj

theorem mixed_information {F : Type} [Fintype F] [Nonempty F]
    (bits k j : Nat) (tag : F → Fin (2^bits)) (inj : Function.Injective tag)
    (h₂ : 2^k ∣ Fintype.card F) (h₃ : 3^j ∣ Fintype.card F) :
    2^k * 3^j ≤ 2^bits := by
  have hc : Nat.Coprime 2 3 := by decide
  have hd := ((hc.pow_left k).pow_right j).mul_dvd_of_dvd_of_dvd h₂ h₃
  exact le_trans (Nat.le_of_dvd Fintype.card_pos hd) (tag_budget tag inj)

theorem mixed_tag_empty {F : Type} [Fintype F]
    (bits k j : Nat) (tag : F → Fin (2^bits)) (inj : Function.Injective tag)
    (h₂ : 2^k ∣ Fintype.card F) (h₃ : 3^j ∣ Fintype.card F)
    (gap : 2^bits < 2^k*3^j) : IsEmpty F := by
  classical
  refine ⟨fun h => ?_⟩
  haveI : Nonempty F := ⟨h⟩
  exact (not_le_of_gt gap) (mixed_information bits k j tag inj h₂ h₃)

#print axioms tag_budget
#print axioms mixed_information
#print axioms mixed_tag_empty
end FiberInformation2647
