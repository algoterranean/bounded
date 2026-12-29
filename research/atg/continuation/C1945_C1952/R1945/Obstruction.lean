import Std
namespace R1945

theorem omittedSearch {X W : Type} (valid : X → W → Prop)
    (x : X) (none : ∀ w, ¬valid x w) : ¬∀ x, ∃ w, valid x w := by
  intro h
  obtain ⟨w,hw⟩ := h x
  exact none w hw

theorem finiteUnionFailure {A W : Type} (solve : A → W → Prop) (valid : W → Prop)
    (a : A) (w : W) (hworks : solve a w) (hvalid : valid w) :
    ¬(∀ a w, solve a w → ¬valid w) := by
  intro h
  exact h a w hworks hvalid

theorem injectionFailure (f : Nat → Nat) (a : Nat)
    (hRange : ∀ x, x < 2*a → f x < a)
    (hInjective : ∀ x y, x < 2*a → y < 2*a → f x = f y → x = y) :
    ¬(∀ g : Nat → Nat, (∀ x, x < 2*a → g x < a) →
      ∃ x y, x < 2*a ∧ y < 2*a ∧ x ≠ y ∧ g x = g y) := by
  intro h
  obtain ⟨x,y,hx,hy,hne,heq⟩ := h f hRange
  exact hne (hInjective x y hx hy heq)

theorem uniformFailureThreshold (p : Nat → Nat) (total : Nat)
    (x : Nat) (h : 3*p x ≤ 2*total) : 3*(total-p x) ≥ total := by omega

#print axioms omittedSearch
#print axioms finiteUnionFailure
#print axioms injectionFailure
#print axioms uniformFailureThreshold
end R1945
