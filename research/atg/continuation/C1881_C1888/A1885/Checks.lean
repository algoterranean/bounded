import Std
namespace A1885

def Less {α : Type} (sat : α → Prop) (lt : α → α → Prop) (w : α) : Prop :=
  ∃ z, sat z ∧ lt z w

theorem prefixPartition {α ι : Type} (sat : α → Prop) (lt : α → α → Prop)
    (branch : ι → α → Prop) (w : α)
    (cover : ∀ z, lt z w ↔ ∃ i, branch i z) (hnegs : ∀ i z, branch i z → ¬ sat z) :
    ¬ Less sat lt w := by
  rintro ⟨z, hs, hl⟩
  obtain ⟨i, hi⟩ := (cover z).mp hl
  exact hnegs i z hi hs

def Fallback (sat : α → Prop) (zero : α) (t : Bool) (x : α) : Prop :=
  (t = true ∧ x = zero) ∨ (t = false ∧ sat x)

theorem fallbackUnique {α : Type} (sat : α → Prop) (zero : α)
    (omission : ∀ x, ¬ sat x)
    {t : Bool} {x : α} (h : Fallback sat zero t x) :
    t = true ∧ x = zero := by
  rcases h with h | h
  · exact h
  · exact False.elim (omission x h.2)

theorem fallbackTransport {α : Type} (sat : α → Prop) (zero : α) :
    (∃ x, sat x) ↔ ∃ x, Fallback sat zero false x := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x, Or.inr ⟨rfl,h⟩⟩
  · rintro ⟨x,h⟩; rcases h with h | h
    · simp at h
    · exact ⟨x,h.2⟩

theorem earlierTarget (Roster : Nat → Prop) (parent target : Nat)
    (allEarlier : ∀ j, Roster j → j < parent) (actual : Roster target) : target < parent :=
  allEarlier target actual

theorem noNegTag {α : Type} (sat : α → Prop) (w : α) (h : sat w)
    (safe : ∀ x, ¬ sat x) : False := safe w h

#print axioms prefixPartition
#print axioms fallbackUnique
#print axioms fallbackTransport
end A1885
