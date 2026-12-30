import Lean
namespace Root1607
theorem saturated_guard_never_matches {P K Y : Type}
    (matchGuard : K → Prop) (key : Y → K) (realizes : P → Y → Prop)
    (pass : P → Prop)
    (section_ok : ∀ k, matchGuard k → ∃ y, key y = k ∧ ∃ p, realizes p y)
    (complete : ∀ k y p, matchGuard k → key y = k → realizes p y → pass p)
    (winning : ∀ p, ¬ pass p) : ∀ k, ¬ matchGuard k := by
  intro k h
  rcases section_ok k h with ⟨y,ky,p,pr⟩
  exact winning p (complete k y p h ky pr)

theorem polarity_section {P Y K : Type} (key : P → K) (bit : P → Bool)
    (chartKey : Y → K) (chartBit : Y → Bool)
    (realizes : ∀ y, ∃ p, key p = chartKey y ∧ bit p = chartBit y)
    (intrinsic : ∀ p q, key p = key q → bit p = bit q)
    (p : P) (y : Y) (h : key p = chartKey y) : bit p = chartBit y := by
  rcases realizes y with ⟨q,hq, bq⟩
  exact (intrinsic p q (h.trans hq.symm)).trans bq

theorem shorten {Old New : Type} (oldPass : Old → Prop) (newPrefix : New → Prop)
    (lift : Old → New) (preserve : ∀ x, oldPass x → newPrefix (lift x))
    (noPrefix : ∀ y, ¬ newPrefix y) : ∀ x, ¬ oldPass x :=
  fun x hx => noPrefix (lift x) (preserve x hx)

theorem fake_image_not_saturated :
    (∃ y : Bool, y = true) ∧ ¬ (∀ y : Bool, y = true) := by decide
#print axioms saturated_guard_never_matches
#print axioms polarity_section
#print axioms shorten
#print axioms fake_image_not_saturated
end Root1607
