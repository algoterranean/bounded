import Std
namespace G1948

theorem accept_clause_sound {W C : Type} (Accept : W → Prop) (Clause : C → W → Prop)
    (checked : ∀ c w, Accept w → ¬¬Clause c w) :
    ∀ w, Accept w → ∀ c, Clause c w := by
  classical
  intro w hw c
  exact Classical.byContradiction (checked c w hw)

theorem omitted_guard {W : Type} (Reach Guard : W → Prop)
    (checked : ∀ w, Reach w → ¬¬Guard w) (w : W) (h : Reach w) : Guard w := by
  classical
  exact Classical.byContradiction (checked w h)

theorem smaller_not_accept {W : Type} (Accept : W → Prop) (Earlier : W → W → Prop)
    (w : W) (min : ∀ z, Accept z → ¬Earlier z w)
    (z : W) (h : Earlier z w) : ¬Accept z := fun ha => min z ha h

theorem earlier_terminal {W : Type} (Accept Val Clause Sink : W → Prop)
    (Earlier : W → W → Prop) (w : W)
    (min : ∀ z, Accept z → ¬Earlier z w)
    (cover : ∀ z, Accept z ∨ Clause z ∨ Sink z)
    (clause_bad : ∀ z, Clause z → ¬Val z)
    (z : W) (hv : Val z) (hl : Earlier z w) : Sink z := by
  rcases cover z with ha | hc | hs
  · exact False.elim (min z ha hl)
  · exact False.elim (clause_bad z hc hv)
  · exact hs

theorem zero_first {W : Type} (Reached Accept : W → Prop) (bit : W → Bool)
    (zeroImpossible : ∀ z, Reached z → Accept z → bit z = false → False)
    (z : W) (hr : Reached z) (ha : Accept z) : bit z = true := by
  cases h : bit z with
  | false => exact False.elim (zeroImpossible z hr ha h)
  | true => rfl

#print axioms accept_clause_sound
#print axioms omitted_guard
#print axioms smaller_not_accept
#print axioms earlier_terminal
#print axioms zero_first
end G1948
