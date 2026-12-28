import Std

namespace CycleL1289

/-- Boolean skeleton of original unmodified checker.
All physical/code/clock/YES facts are independent of supplied candidate v. -/
def oldQ (marked static yes no valid : Prop) : Prop :=
  static ∧ (¬marked ∨ yes ∨ (no ∧ ¬valid))

/-- Keeping exactly the same record while changing the proposed witness can
break the old Q only if the new candidate genuinely verifies. -/
theorem same_record_failed_candidate
    (marked static yes no v₀ v : Prop)
    (ok : oldQ marked static yes no v₀)
    (bad : ¬ oldQ marked static yes no v) :
    v := by
  apply Classical.byContradiction
  intro hv
  apply bad
  exact ⟨ok.1, by
    rcases ok.2 with h | h | ⟨hn, hnv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hn, hv⟩)⟩

/-- An open causal guard with a provable real continuation and exclusive
same-key failure conclusion yields a prior existential SAT statement. -/
theorem guard_continuation_exist
    {S Z W : Type}
    (guard : S → Prop) (compatible : S → Z → Prop)
    (valid : S → W → Prop) (witness : S → Z → W)
    (hasContinuation : ∀ s, guard s → ∃ z, compatible s z)
    (onlyTarget : ∀ s z, guard s → compatible s z → valid s (witness s z))
    (s : S) (hs : guard s) : ∃ w, valid s w := by
  obtain ⟨z, hz⟩ := hasContinuation s hs
  exact ⟨witness s z, onlyTarget s z hs hz⟩

/-- An intermediate causal guard between a genuine SAT witness relation
and its existence assertion has exactly SAT's truth values. -/
theorem guard_decides_sat
    {F Z W : Type}
    (A : F → Z → Prop) (valid : F → W → Prop) (B : F → Prop)
    (positive : ∀ f, (∃ w, valid f w) → ∃ z, A f z)
    (left : ∀ f z, A f z → B f)
    (right : ∀ f, B f → ∃ w, valid f w)
    (f : F) : B f ↔ ∃ w, valid f w := by
  constructor
  · exact right f
  · intro hv
    obtain ⟨z, hz⟩ := positive f hv
    exact left f z hz

#print axioms same_record_failed_candidate
#print axioms guard_continuation_exist
#print axioms guard_decides_sat
end CycleL1289
