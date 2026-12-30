import Std
namespace Z2579

/-- Abstract kernel of higher-closed model obstruction: absence of a boundary
in inner model and reflection of the unbounded actual certificate tuple
exclude boundary throughout the target-theory extensions. -/
theorem noBoundaryExtension {E I : Type} (inner : Prop) (boundary : E → I → Prop)
    (noInner : ¬ inner)
    (reflect : ∀ e i, boundary e i → inner) :
    ∀ e i, ¬ boundary e i := by
  intro e i hb
  exact noInner (reflect e i hb)

/-- Uniform negative length bound uses genuine tail completeness, not
merely EF completeness. This abstracts the actual padding/projection step. -/
theorem uniformLength {I P : Type} (positive : I → Prop) (proof : I → P → Prop)
    (plen : P → Nat) (L : Nat)
    (tail : ∀ i, positive i ∨ ∃ p, proof i p ∧ plen p≤L)
    (noPos : ∀ i : I, ¬positive i) :
    ∀ i, ∃ p, proof i p ∧ plen p≤L := by
  intro i
  rcases tail i with h | h
  · exact False.elim (noPos i h)
  · exact h

/-- Local predecessor proof existence from no adjacent pair plus total signs.
Unlike fixed-cap transformer theorem, this uses tail coverage at every row. -/
theorem predecessorUniform {P W : Type} (pos : Nat → W → Prop)
    (neg : Nat → P → Prop) (plen : P → Nat) (L : Nat)
    (total : ∀ i, (∃ w, pos i w) ∨ ∃ p, neg i p ∧ plen p≤L)
    (noPair : ∀ i w p, pos i w → neg (i+1) p → False) :
    ∀ i p, neg (i+1) p → ∃ q, neg i q ∧ plen q≤L := by
  intro i p hp
  rcases total i with h | h
  · obtain ⟨w,hw⟩ := h
    exact False.elim (noPair i w p hw hp)
  · exact h

/-- Standard external finite kernel of the reverse-length proof existence
induction. This is not internal PIND in the hypothetical PV model. -/
theorem reverseBoundedProofs {P : Type} (neg : Nat → P → Prop)
    (plen : P → Nat) (L n : Nat)
    (last : ∃ p, neg n p ∧ plen p≤L)
    (stepLaw : ∀ i<n, ∀ p, neg (i+1) p → plen p≤L →
      ∃ q, neg i q ∧ plen q≤L) :
    ∃ q, neg 0 q ∧ plen q≤L := by
  induction n with
  | zero => exact last
  | succ n ih =>
    obtain ⟨p,hp,hl⟩ := last
    have hprev := stepLaw n (Nat.lt_succ_self n) p hp hl
    exact ih hprev (fun i hi => stepLaw i (Nat.lt_trans hi (Nat.lt_succ_self n)))

/-- The final contradiction needs actual negative-proof soundness, not a
surrogate declaration that the original positive row is absent. -/
theorem actualEndpointConflict {P W : Type} (neg : Nat → P → Prop)
    (pos : Nat → W → Prop) (plen : P → Nat) (L : Nat)
    (p0 : ∃ p, neg 0 p ∧ plen p≤L)
    (w0 : ∃ w, pos 0 w)
    (sound : ∀ p w, neg 0 p → pos 0 w → False) : False := by
  obtain ⟨p,hp,_⟩ := p0
  obtain ⟨w,hw⟩ := w0
  exact sound p w hp hw

#print axioms noBoundaryExtension
#print axioms uniformLength
#print axioms predecessorUniform
#print axioms reverseBoundedProofs
#print axioms actualEndpointConflict
end Z2579
