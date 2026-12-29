import Std
namespace L1870

/-- A selected row whose actual independent prerequisites are all known is solved. -/
theorem frontier_complete {R K : Type} (prereq : R → K → Prop)
    (known : K → Prop) (available : R → Prop)
    (lift : ∀ r, (∀ k, prereq r k → known k) → available r)
    (r : R) (notAvailable : ¬ available r) :
    ∃ k, prereq r k ∧ ¬ known k := by
  classical
  by_cases h : ∃ k, prereq r k ∧ ¬ known k
  · exact h
  · exact False.elim (notAvailable (lift r (by
      intro k hk
      by_cases hp : known k
      · exact hp
      · exact False.elim (h ⟨k,hk,hp⟩)
      )))

/-- Actual unary projection of a genuine row yields its selected prerequisite. -/
theorem selected_atom {R K W A : Type} (rowValid : R → W → Prop)
    (atomValid : K → A → Prop) (prereq : R → K → Prop)
    (proj : R → K → W → A)
    (sound : ∀ r k w, prereq r k → rowValid r w → atomValid k (proj r k w))
    (r : R) (w : W) (hw : rowValid r w) (known : K → Prop)
    (available : R → Prop)
    (lift : ∀ r, (∀ k, prereq r k → known k) → available r)
    (hn : ¬ available r) :
    ∃ k, prereq r k ∧ ¬ known k ∧ atomValid k (proj r k w) := by
  obtain ⟨k,hk,hnot⟩ := frontier_complete prereq known available lift r hn
  exact ⟨k,hk,hnot,sound r k w hk hw⟩

theorem progress_discover (Q A d p : Nat) (hd : d < Q) (hp : p ≤ A) :
    d+p < (d+1)+p ∧ (d+1)+p ≤ Q+A := by omega

theorem progress_promote (Q A d p : Nat) (hd : d ≤ Q) (hp : p < A) :
    d+p < d+(p+1) ∧ d+(p+1) ≤ Q+A := by omega

/-- Generated-key occurrence counting with uniform per-discovery bound. -/
theorem key_fuel (Q q A d p : Nat) (hd : d ≤ Q) (hA : A ≤ Q*q) (hp : p ≤ A) :
    d+p ≤ Q+Q*q := by omega

/-- Replay state may depend on one root payload, not the discarded exposure. -/
theorem replay_factor {W A S : Type} (normalize : W → A) (update : A → S)
    (w z : W) (h : normalize w = normalize z) :
    update (normalize w) = update (normalize z) := congrArg update h

#print axioms frontier_complete
#print axioms selected_atom
#print axioms progress_discover
#print axioms progress_promote
#print axioms key_fuel
#print axioms replay_factor
end L1870
