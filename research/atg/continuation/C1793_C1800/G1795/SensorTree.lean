import Lean
namespace G1795
theorem genuineObservationIncluded (width a : Nat) (ha : a < 2^width) :
    a ∈ List.range (2^width) := List.mem_range.mpr ha

theorem menuReplay {Q R : Type} (term : R → Q) (menu : Q → Prop)
    (pass : R → Prop) (closed : ∀ r, pass r → menu (term r))
    (r : R) (hr : pass r) : menu (term r) := closed r hr

theorem twoDummyRounds {α β γ : Type} (OriginalPass : α → Prop)
    (Dummy₁ : β → Prop) (Dummy₂ : γ → Prop)
    (noOriginal : ∀ a, ¬ OriginalPass a) :
    ∀ a b c, ¬ (Dummy₁ b ∧ Dummy₂ c ∧ OriginalPass a) := by
  intro a b c h
  exact noOriginal a h.2.2

theorem literalImageCover {α β : Type} (out : α → β) (names : List α)
    (x : α) (hx : x ∈ names) : out x ∈ names.map out :=
  List.mem_map.mpr ⟨x,hx,rfl⟩

#print axioms genuineObservationIncluded
#print axioms menuReplay
#print axioms twoDummyRounds
#print axioms literalImageCover
end G1795
