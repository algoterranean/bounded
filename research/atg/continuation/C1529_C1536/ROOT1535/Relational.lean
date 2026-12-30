import Lean
namespace Root1535
theorem diff_signature_distinct {W T : Type} (sig : W → T) {a b : W}
    (h : sig a ≠ sig b) : a ≠ b := by
  intro hab
  exact h (congrArg sig hab)
theorem partition_exact {K W : Type} (block : K → Nat) (rep : Nat → W)
    (distinct : ∀ i j, i ≠ j → rep i ≠ rep j) (a b : K) :
    rep (block a) = rep (block b) ↔ block a = block b := by
  constructor
  · intro h
    by_cases hn : block a = block b
    · exact hn
    · exact False.elim (distinct _ _ hn h)
  · exact congrArg rep
theorem typed_section {K W T : Type} (part : K → Nat) (cell : Nat → T)
    (rep : Nat → W) (sig : W → T)
    (h : ∀ j, sig (rep j) = cell j) : ∀ i, sig (rep (part i)) = cell (part i) := by
  intro i
  exact h (part i)
theorem finite_type_transfer {X B : Type} (sig : X → B) (C : B → Prop)
    (P : B → Prop) (transport_in : ∀ x, P (sig x))
    (transport_out : ∀ b, P b → ∃ x, sig x = b) :
    (∃ x, C (sig x)) ↔ (∃ b, P b ∧ C b) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨sig x,transport_in x,h⟩
  · rintro ⟨b,hp,hc⟩
    rcases transport_out b hp with ⟨x,hx⟩
    refine ⟨x, ?_⟩
    rw [hx]
    exact hc
end Root1535
