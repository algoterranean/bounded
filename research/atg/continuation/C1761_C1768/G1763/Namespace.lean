import Std
namespace G1763
theorem projectedSafety {F W T : Type} (Val : F → W → Prop)
    (ForbiddenToken : T → Prop) (project : F → W → T)
    (f : F) (h : ∀ w, Val f w → ForbiddenToken (project f w))
    (hOmit : ∀ t, ¬ ForbiddenToken t) : ∀ w, ¬ Val f w :=
  fun w hw => hOmit _ (h w hw)
theorem eligibleReadout {J Z S : Type}
    (R : J → Z → Prop) (Acc : J → S → Prop) (extra : J → Z → S)
    (hAuth : ∀ j z, R j z → Acc j (extra j z)) :
    ∀ j z, R j z → ∃ s, Acc j s :=
  fun j z hz => ⟨extra j z, hAuth j z hz⟩
-- Use a transparent order representing ordinary-ranked phase above base phase.
def lower (l i l' i' : Nat) : Prop :=
    l < l' ∨ (l = l' ∧ i < i')
theorem layerSwitch (i k : Nat) : lower 0 k 1 i := by
  exact Or.inl (by decide)
theorem stageSwitch (l i k : Nat) (h : k < i) : lower l k l i :=
  Or.inr ⟨rfl,h⟩
theorem noReturn (i k : Nat) : ¬ lower 1 i 0 k := by
  intro h; cases h with
  | inl hlt => omega
  | inr hsame => omega
end G1763
#print axioms G1763.projectedSafety
#print axioms G1763.eligibleReadout
#print axioms G1763.layerSwitch
#print axioms G1763.stageSwitch
#print axioms G1763.noReturn
