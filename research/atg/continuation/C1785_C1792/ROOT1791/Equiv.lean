import Std
namespace Root1791

-- Abstract local quantified logic. Cap arithmetic and checked padding
-- interfaces are supplied separately, not hidden as new Lean axioms.
theorem eventual_to_paid {F P Z : Type} (taut : F → Prop)
    (long : P → F → Prop) (short : F → Z → Prop)
    (paid : P → F → Z → Prop) (proof : F → Z → Prop)
    (pad : P → F → F) (project : P → F → Z → Z)
    (padLong : ∀ p f, long p (pad p f))
    (padTaut : ∀ p f, taut f → taut (pad p f))
    (transport : ∀ p f z, proof (pad p f) z →
      short (pad p f) z → proof f (project p f z) ∧ paid p f (project p f z))
    (eventual : ∃ p, ∀ f, long p f → taut f → ∃ z, proof f z ∧ short f z) :
    ∃ p, ∀ f, taut f → ∃ z, proof f z ∧ paid p f z := by
  obtain ⟨p,h⟩ := eventual
  refine ⟨p,?_⟩
  intro f ht
  obtain ⟨z,hp,hs⟩ := h (pad p f) (padLong p f) (padTaut p f ht)
  exact ⟨project p f z,transport p f z hp hs⟩

theorem paid_to_eventual {F P Z : Type} (taut : F → Prop)
    (long : P → F → Prop) (short : F → Z → Prop)
    (paid : P → F → Z → Prop) (proof : F → Z → Prop)
    (absorb : ∀ p f z, long p f → paid p f z → short f z)
    (paidAll : ∃ p, ∀ f, taut f → ∃ z, proof f z ∧ paid p f z) :
    ∃ p, ∀ f, long p f → taut f → ∃ z, proof f z ∧ short f z := by
  obtain ⟨p,h⟩ := paidAll
  refine ⟨p,?_⟩
  intro f hl ht
  obtain ⟨z,hp,hb⟩ := h f ht
  exact ⟨z,hp,absorb p f z hl hb⟩

theorem verified_simulation {F P Z W : Type} (taut : F → Prop)
    (c : P → F → Z → Prop) (cap : P → F → Z → Prop)
    (ef : F → W → Prop) (efcap : P → F → W → Prop)
    (sim : P → F → Z → W)
    (hSim : ∀ p f z, c p f z → cap p f z → ef f (sim p f z) ∧ efcap p f (sim p f z))
    (hTotal : ∃ p, ∀ f, taut f → ∃ z, c p f z ∧ cap p f z) :
    ∃ p, ∀ f, taut f → ∃ w, ef f w ∧ efcap p f w := by
  obtain ⟨p,h⟩ := hTotal
  refine ⟨p,?_⟩
  intro f ht
  obtain ⟨z,hc,hb⟩ := h f ht
  exact ⟨sim p f z,hSim p f z hc hb⟩

theorem omitted_anchor_refutes_paid {F P Z : Type} (taut : F → Prop)
    (proof : F → Z → Prop) (paid : P → F → Z → Prop)
    (anchor : F) (ht : taut anchor) (hOmit : ∀ z, ¬ proof anchor z) :
    ¬ ∃ p, ∀ f, taut f → ∃ z, proof f z ∧ paid p f z := by
  rintro ⟨p,h⟩
  obtain ⟨z,hp,_⟩ := h anchor ht
  exact hOmit z hp

#print axioms eventual_to_paid
#print axioms paid_to_eventual
#print axioms verified_simulation
#print axioms omitted_anchor_refutes_paid
end Root1791
