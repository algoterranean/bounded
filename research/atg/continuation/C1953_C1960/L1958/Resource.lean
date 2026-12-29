import Std

theorem clippedFuel (elapsed horizon collect : Nat)
    (h : elapsed ≤ horizon) (hc : elapsed ≤ collect) :
    elapsed ≤ min horizon collect := Nat.le_min.mpr ⟨h,hc⟩

theorem inversionContradiction (Image : Type) (good : Image → Prop)
    (allGood : ∀ x, good x) (bad : ∃ x, ¬good x) : False := by
  obtain ⟨x,h⟩ := bad
  exact h (allGood x)

theorem prefixStep (parent zero one selected : Prop)
    (hsplit : parent → zero ∨ one) (hp : parent)
    (hselection : selected ↔ zero) :
    (selected → zero) ∧ (¬selected → one) := by
  constructor
  · exact hselection.mp
  · intro hn
    rcases hsplit hp with hz | ho
    · exact False.elim (hn (hselection.mpr hz))
    · exact ho

theorem lengthInitialProjection (inside : Nat → Prop)
    (L x : Nat) (full : ∀ z, z ≤ L → inside z) (hx : x ≤ L) :
    inside x := full x hx

#print axioms clippedFuel
#print axioms inversionContradiction
#print axioms prefixStep
#print axioms lengthInitialProjection
