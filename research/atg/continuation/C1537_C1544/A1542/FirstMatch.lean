import Std

theorem matchedIndex (s t : Nat) (h : s ≤ t) : s < t+1 := by omega

theorem providerCorrect (sat verifies : Prop) (sound : verifies → sat)
    (complete : sat → verifies) : verifies ↔ sat :=
  ⟨sound,complete⟩

theorem simultaneousEarlier {P : Nat → Prop} (k s : Nat)
    (h : ∀ i, i ≤ k → P i) (hs : s ≤ k) : P s := h s hs

theorem representedNegative (sat valid : Prop) (h : valid → sat)
    (noSAT : ¬sat) : ¬valid := fun a => noSAT (h a)

#print axioms providerCorrect
#print axioms representedNegative
