import Std
namespace Z2555

/-- A pure abstract consistency transfer. External higher-closure theorem
is an explicit premise, not a purported Lean proof of first-order model theory. -/
theorem ruleCriterion (ruleCons fullCons : Prop)
    (higherClosed : ruleCons → fullCons)
    (restrict : fullCons → ruleCons) : ruleCons ↔ fullCons :=
  ⟨higherClosed, restrict⟩

/-- If finite nested rule layers are consistent and compactness is available,
the full rule theory is consistent. -/
theorem finiteLayers (layerCons : Nat → Prop) (ruleCons : Prop)
    (finite : ∀ n, layerCons n)
    (compactness : (∀ n, layerCons n) → ruleCons) : ruleCons :=
  compactness finite

/-- An abstract conservative transfer of a rule: the target has no new
conclusions of the relevant fragment, and base is rule-closed.
The premises are deliberately explicit. -/
theorem conservativeRule {S : Type} (base ext : S → Prop)
    (premises : S → S → Prop)
    (closedBase : ∀ p q, base p → premises p q → base q)
    (reflectPrem : ∀ p, ext p → base p)
    (extend : ∀ q, base q → ext q) :
    ∀ p q, ext p → premises p q → ext q := by
  intro p q hp hr
  exact extend q (closedBase p q (reflectPrem p hp) hr)

/-- The precise model-level higher closure requirement for one failed PIND
instance: a mixed-sign boundary from the ambient produces a contradiction
if existential negative-boundary reflection is available. -/
theorem higherBoundary {I : Type} (inner outer : I → Prop) (succ : I → I)
    (reflect : ∀ i, inner i ↔ outer i)
    (innerNo : ∀ i, ¬ (inner i ∧ ¬ inner (succ i))) :
    ¬ (∃ i : I, outer i ∧ ¬ outer (succ i)) := by
  intro h
  obtain ⟨i,h1,h2⟩ := h
  exact innerNo i ⟨(reflect i).mpr h1,fun hi => h2 ((reflect (succ i)).mp hi)⟩

/-- An actual universal signed status extension is sufficient to negate
the original hard-tail sentence; no certified strengthening used. -/
theorem signedTail {F : Type} (tail taut counter short : F → Prop)
    (signed : ∀ f, tail f → counter f ∨ short f)
    (sound : ∀ f, counter f → ¬taut f) :
    ∀ f, tail f → taut f → short f := by
  intro f ht ha
  rcases signed f ht with h | h
  · exact False.elim (sound f h ha)
  · exact h

#print axioms ruleCriterion
#print axioms finiteLayers
#print axioms conservativeRule
#print axioms higherBoundary
#print axioms signedTail
end Z2555
