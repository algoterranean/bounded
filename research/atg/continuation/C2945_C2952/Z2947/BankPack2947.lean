import Std
namespace ATG.C2947

/-- A positive-only bounded witness pack does not require a signing rule
for unmarked positions. Later witness exclusion suffices. -/
theorem exact_positive_pack {I W : Type} (mark : I → Bool)
    (witness : I → W) (R : I → W → Prop)
    (marked_sound : ∀ i, mark i = true → R i (witness i))
    (unmarked_omitted : ∀ i w, mark i = false → ¬ R i w) :
    ∀ i, mark i = true ↔ ∃ w, R i w := by
  intro i
  constructor
  · intro h; exact ⟨witness i,marked_sound i h⟩
  · rintro ⟨w,hw⟩
    cases hm : mark i with
    | true => rfl
    | false => exact False.elim (unmarked_omitted i w hm hw)

/-- A deterministic, stateless bank agrees with some globally admissible
completion on every key in a good finite region. No exact counter is needed
by the executing program. -/
theorem completed_truth {K A : Type} (region : K → Bool)
    (bank exactOracle : K → A) (valid : K → A → Prop)
    (bankValid : ∀ x, region x = true → valid x (bank x))
    (exactValid : ∀ x, valid x (exactOracle x)) :
    ∃ oracle : K → A, (∀ x, valid x (oracle x)) ∧
      ∀ x, region x = true → oracle x = bank x := by
  refine ⟨fun x => if region x then bank x else exactOracle x,?_,?_⟩
  · intro x
    cases h : region x with
    | false => simpa [h] using exactValid x
    | true => simpa [h] using bankValid x h
  · intro x h; simp [h]

/-- Freezing an independent, hidden stateless oracle preserves the stripping
factorization: if retained data coincide, any fixed later continuation on that
oracle sees identical inputs. -/
theorem frozen_bank_factor {B P A : Type} (bank : B)
    (continuation : B → P → A) (p q : P) (h : p=q) :
    continuation bank p = continuation bank q := by rw [h]

#print axioms exact_positive_pack
#print axioms completed_truth
#print axioms frozen_bank_factor
end ATG.C2947
