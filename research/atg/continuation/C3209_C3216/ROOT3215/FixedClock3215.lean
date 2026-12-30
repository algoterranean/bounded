import Std

namespace FixedClock3215
/- A fixed externally clocked native evaluator has either no terminal or a
    first terminal sign. Q retains the genuine original record. -/
variable {F W Z : Type}
variable (val : F → W → Prop) (eval : F → Option Bool)
variable (q : F → W → Z → Prop) (dummy : W)
variable (he : ∀ f w z, q f w z → ∃ b, eval f = some b)
variable (yes : ∀ f w z, q f w z → eval f = some true → ∃ a, val f a)
variable (no : ∀ f w z, q f w z → eval f = some false → ¬ val f w)
variable (d : ∀ f w, ∃ z, q f w z)

include dummy he d in
theorem noTimeout (f : F) : ∃ b, eval f = some b := by
  obtain ⟨z,hz⟩ := d f dummy
  exact he f dummy z hz

include dummy yes no d in
theorem signCorrect (f : F) (b : Bool) (hb : eval f = some b) :
    (b = true ↔ ∃ a, val f a) := by
  cases b
  · constructor
    · intro h; cases h
    · rintro ⟨a,ha⟩
      obtain ⟨z,hz⟩ := d f a
      exact False.elim (no f a z hz hb ha)
  · constructor
    · intro _
      obtain ⟨z,hz⟩ := d f dummy
      exact yes f dummy z hz hb
    · intro _; rfl

include dummy yes no d in
theorem noBadLeaf (f : F) (b c : Bool)
    (hb : eval f = some b)
    (leaf : c = true ↔ ∃ a, val f a) : b = c := by
  have h := signCorrect val eval q dummy yes no d f b hb
  cases b <;> cases c <;> simp_all

include dummy yes no d in
theorem noBadSplit (f l r : F) (b bl br : Bool)
    (hb : eval f = some b) (hl : eval l = some bl) (hr : eval r = some br)
    (split : (∃ a, val f a) ↔ (∃ a, val l a) ∨ (∃ a, val r a)) :
    b = (bl || br) := by
  have h := signCorrect val eval q dummy yes no d f b hb
  have h₁ := signCorrect val eval q dummy yes no d l bl hl
  have h₂ := signCorrect val eval q dummy yes no d r br hr
  cases b <;> cases bl <;> cases br <;> simp_all

/-- A fixed constructive alternative can be named by true-open axioms.
    Existence of a passing Q follows if there is no checked fault at all. -/
theorem noFaultTotal {Fault : Type} (bad : Fault → Prop)
    (alt : ∀ f w, (∃ z, q f w z) ∨ (∃ a, bad a))
    (safe : ∀ a, ¬ bad a) : ∀ f w, ∃ z, q f w z := by
  intro f w
  rcases alt f w with h | ⟨a,ha⟩
  · exact h
  · exact False.elim (safe a ha)

#print axioms noFaultTotal
#print axioms noTimeout
#print axioms signCorrect
#print axioms noBadLeaf
#print axioms noBadSplit
end FixedClock3215
