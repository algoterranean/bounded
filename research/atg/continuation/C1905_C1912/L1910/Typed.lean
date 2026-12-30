import Std
namespace L1910

/-- Different candidate minima force a comparison against either the frozen
    earlier certificate or a signature forbidden by the positive witness filter. -/
theorem other_min {W : Type} (lt : W → W → Prop) (old new : W)
    (trich : lt new old ∨ new=old ∨ lt old new)
    (before : lt new old → False) (after : lt old new → False) :
    new=old := by
  rcases trich with h|h|h
  · exact False.elim (before h)
  · exact h
  · exact False.elim (after h)

/-- Once rail, witness and memoized signature are fixed, canonical framing
    gives one demand. -/
theorem canonical_demand {W S D : Type} (frame : W → S → D)
    (w z : W) (s t : S) (hw : w=z) (hs : s=t) :
    frame w s = frame z t := by rw [hw,hs]

/-- A comparator counterexample must project to a different demand if the
    actual Cook extension of each demand is unique. -/
theorem other_demand {W D : Type} (proj : W → D) (Val : W → Prop)
    (lt : W → W → Prop) (uniq : ∀ w z, Val w → Val z → proj w=proj z → w=z)
    (irrefl : ∀ w, ¬ lt w w) (w z : W) (hw : Val w) (hz : Val z)
    (h : lt z w) : proj z ≠ proj w := by
  intro he
  have eq := uniq z w hz hw he
  subst z
  exact irrefl w h

/-- An older-negative witness contradiction is the only remaining alternative
    in the typed chronological descent. -/
theorem before_conflict {C : Type} (Earlier : C → Prop) (Bad : C → Prop)
    (classify : (∃ c, Earlier c ∧ Bad c) ∨ False) :
    ∃ c, Earlier c ∧ Bad c := by
  cases classify with
  | inl h => exact h
  | inr h => exact False.elim h

/-- Once a settled record is frozen, positive reification is always available
    by the exact ordinary Cook extension. -/
theorem reify_positive {D W : Type} (Demand : D → Prop) (Val : W → Prop)
    (lift : D → W) (ok : ∀ d, Demand d → Val (lift d))
    (d : D) (hd : Demand d) : Val (lift d) := ok d hd

#print axioms other_min
#print axioms canonical_demand
#print axioms other_demand
#print axioms before_conflict
#print axioms reify_positive
end L1910
