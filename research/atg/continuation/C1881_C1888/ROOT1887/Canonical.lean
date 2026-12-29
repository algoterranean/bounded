import Std
namespace Canonical

/-- Reflection of a bounded existential through one actual selected witness. -/
theorem selected_reflection {A : Type} (Member : A → Prop) (R : A → Prop)
    (sel : A) (stored : Member sel) (complete : (∃ x, R x) → R sel) :
    (∃ x, R x) ↔ ∃ x, Member x ∧ R x := by
  constructor
  · intro h; exact ⟨sel, stored, complete h⟩
  · intro h; obtain ⟨x,_,hx⟩ := h; exact ⟨x,hx⟩

/-- Open/sharply bounded Π₂ transfer using a represented actual selector. -/
theorem pi2_transfer {A B : Type} (InA : A → Prop) (InB : B → Prop)
    (R : A → B → Prop) (sel : A → B)
    (hs : ∀ a, InA a → InB (sel a))
    (hc : ∀ a, (∃ b, R a b) → R a (sel a))
    (ambient : ∀ a, ∃ b, R a b) :
    ∀ a, InA a → ∃ b, InB b ∧ R a b := by
  intro a ha
  exact ⟨sel a, hs a ha, hc a (ambient a)⟩

/-- A represented least ambient witness is also internally least. -/
theorem least_restrict {A : Type} (Member R : A → Prop) (Lt : A → A → Prop)
    (w : A) (hm : Member w) (hr : R w)
    (least : ∀ z, R z → ¬ Lt z w) :
    Member w ∧ R w ∧ ∀ z, Member z → R z → ¬ Lt z w := by
  exact ⟨hm, hr, fun z _ hz => least z hz⟩

/-- A violated adjacent truth bit exposes a violated induction implication. -/
theorem mask_bad_step {A : Type} (v : Nat → A) (P : A → Prop)
    (bits : Nat → Bool) (i : Nat)
    (exactTruth : ∀ j, bits j = true ↔ P (v j))
    (h1 : bits i = true) (h0 : bits (i+1) = false) :
    ¬ (P (v i) → P (v (i+1))) := by
  intro h
  have ht := (exactTruth (i+1)).mpr (h ((exactTruth i).mp h1))
  rw [h0] at ht
  contradiction

/-- Failure of a finite roster test gives an actual offending member. -/
theorem failure_choice {A : Type} (Safe : Prop) (Checks : A → Prop)
    (roster : List A) (bad : ¬(Safe ∧ ∀ i ∈ roster, Checks i)) :
    ¬Safe ∨ ∃ i ∈ roster, ¬Checks i := by
  classical
  by_cases hs : Safe
  · right
    apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨hs, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun hc => h ⟨i,hi,hc⟩)
  · exact Or.inl hs

#print axioms selected_reflection
#print axioms pi2_transfer
#print axioms least_restrict
#print axioms mask_bad_step
#print axioms failure_choice
end Canonical
