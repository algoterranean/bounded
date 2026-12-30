import Std
namespace ATG.Involution3007
def swap {I F : Type} (E G : I → F) (recognize : F → Option (Bool × I)) (f : F) : F :=
  match recognize f with
  | none => f
  | some (false,i) => G i
  | some (true,i) => E i

theorem swap_involutive {I F : Type} (E G : I → F)
    (rec : F → Option (Bool × I))
    (re : ∀ i, rec (E i) = some (false,i))
    (rg : ∀ i, rec (G i) = some (true,i))
    (sound : ∀ f b i, rec f = some (b,i) → f = if b then G i else E i) :
    ∀ f, swap E G rec (swap E G rec f) = f := by
  intro f
  cases h : rec f with
  | none => simp [swap,h]
  | some t =>
    obtain ⟨b,i⟩ := t
    cases b <;> simp [swap,re,rg,sound f _ _ h]

theorem swap_preserves_measure {I F M : Type} (E G : I → F)
    (rec : F → Option (Bool × I)) (m : F → M)
    (same : ∀ i, m (E i) = m (G i))
    (sound : ∀ f b i, rec f = some (b,i) → f = if b then G i else E i) :
    ∀ f, m (swap E G rec f) = m f := by
  intro f
  cases h : rec f with
  | none => simp [swap,h]
  | some t =>
    obtain ⟨b,i⟩ := t
    cases b
    · have e : f = E i := by simpa using sound f false i h
      have v : swap E G rec f = G i := by simp [swap,h]
      rw [v,e,same]
    · have e : f = G i := by simpa using sound f true i h
      have v : swap E G rec f = E i := by simp [swap,h]
      rw [v,e,same]

theorem swap_correct_iff_totality {I F W C : Type}
    (E G : I → F) (rec : F → Option (Bool × I))
    (re : ∀ i, rec (E i) = some (false,i))
    (sound : ∀ f b i, rec f = some (b,i) → f = if b then G i else E i)
    (Val : F → W → Prop) (R : I → C → Prop)
    (easy : ∀ i, ∃ w, Val (E i) w)
    (guard : ∀ i, (∃ w, Val (G i) w) ↔ (∃ c, R i c)) :
    (∀ f, (∃ w, Val f w) ↔ (∃ w, Val (swap E G rec f) w)) ↔
    (∀ i, ∃ c, R i c) := by
  constructor
  · intro h i
    have v := (h (E i)).mp (easy i)
    have v' : ∃ w, Val (G i) w := by simpa [swap,re] using v
    exact (guard i).mp v'
  · intro h f
    cases r : rec f with
    | none => simp [swap,r]
    | some t =>
      obtain ⟨b,i⟩ := t
      have vg := (guard i).mpr (h i)
      have ve := easy i
      cases b
      · have e : f = E i := by simpa using sound f false i r
        have v : swap E G rec f = G i := by simp [swap,r]
        rw [v,e]
        exact ⟨fun _ => vg,fun _ => ve⟩
      · have e : f = G i := by simpa using sound f true i r
        have v : swap E G rec f = E i := by simp [swap,r]
        rw [v,e]
        exact ⟨fun _ => ve,fun _ => vg⟩

-- A tautological clause with first two literals x0, ¬x0 has eight tokens.
-- Length can be raised in increments of 3 (x0) and 4 (x1).
theorem pad_exact (M : Nat) (h : 16 ≤ M) :
    ∃ a b : Nat, b ≤ 2 ∧ M = 8 + 3*a + 4*b := by
  let b := (M-8)%3
  let a := (M-8-4*b)/3
  refine ⟨a,b,?_⟩
  dsimp [a,b]
  omega

#print axioms swap_involutive
#print axioms swap_preserves_measure
#print axioms swap_correct_iff_totality
#print axioms pad_exact
end ATG.Involution3007
