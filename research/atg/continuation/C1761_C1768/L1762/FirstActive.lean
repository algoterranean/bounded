import Std
namespace L1762

theorem firstActiveEscape (active eligible origRecovery altRecovery J : Prop)
    (orig : active ∧ eligible → origRecovery) (alt : active ∧ ¬ eligible → altRecovery)
    (hs : origRecovery → J) (ht : altRecovery → J) (ha : active) : J := by
  classical
  by_cases he : eligible
  · exact hs (orig ⟨ha,he⟩)
  · exact ht (alt ⟨ha,he⟩)

theorem witnessTransport (Vhigh Vlow LowSig J : Prop)
    (map : Vhigh → Vlow) (sound : LowSig ∧ Vlow → J) (h : Vhigh) (s : LowSig) : J :=
  sound ⟨s,map h⟩

theorem prefixEscape (A : Nat → Prop) (J : Prop) (n : Nat)
    (exit : ∀ i, i<n → A i → J) (finish : (∀ i, i<n → ¬ A i) → J) : J := by
  classical
  by_cases h : ∃ i, i<n ∧ A i
  · obtain ⟨i,hi,ha⟩ := h
    exact exit i hi ha
  · apply finish
    intro i hi ha
    exact h ⟨i,hi,ha⟩

theorem rosterBound (r k maximum : Nat) (h : k ≤ maximum) (hr : 2*maximum ≤ r) : 2*k ≤ r :=
  Nat.le_trans (Nat.mul_le_mul_left 2 h) hr

theorem aliasWarning (r : Nat) (hr : 2 ≤ r) :
    ∃ low origin, 0<low ∧ 2*low≤r ∧ r≤origin := ⟨1,r,by decide,hr,Nat.le_refl r⟩

#print axioms firstActiveEscape
#print axioms witnessTransport
#print axioms prefixEscape
#print axioms rosterBound
#print axioms aliasWarning
end L1762
