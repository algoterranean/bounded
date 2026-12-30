import Lean
namespace Root1591

theorem pinned_agreement {I : Type} (pins actual : I → Bool) (observed : I → Prop)
    (ok : ∀ i, observed i → actual i = pins i)
    (i : I) (h : observed i) : actual i = pins i := ok i h

theorem same_tick {S I : Type} (step : S → Bool → S) (addr : S → I)
    (actual plan : I → Bool) (s t : S)
    (same : s = t) (h : actual (addr s) = plan (addr s)) :
    step s (actual (addr s)) = step t (plan (addr t)) := by
  subst t
  rw [h]

theorem merged_pins {I : Type} (w : I → Bool) (p q : I → Prop)
    (a b : I → Bool) (ha : ∀ i, p i → w i = a i)
    (hb : ∀ i, q i → w i = b i) :
    ∀ i, p i → q i → a i = b i := by
  intro i hp hq
  exact (ha i hp).symm.trans (hb i hq)

theorem conditional_pass (ante pass : Prop) {W : Type} (valid pins : W → Prop)
    (existence : ante → ∃ w, valid w ∧ pins w)
    (replay : ante → ∀ w, valid w → pins w → pass) : ante → pass := by
  intro h
  rcases existence h with ⟨w,hv,hp⟩
  exact replay h w hv hp

#print axioms pinned_agreement
#print axioms same_tick
#print axioms merged_pins
#print axioms conditional_pass
end Root1591
