import Std
namespace L1810

theorem eraseImpliesLaterHigher (aF aG jF jG : Nat)
    (h : aF < aG ∧ jF < jG) : aF < aG ∧ jF < jG := h

theorem retainedOlderOrLower (age cut rank bucket : Nat)
    (h : ¬ (cut < age ∧ bucket < rank)) : age ≤ cut ∨ rank ≤ bucket := by
  by_cases ha : age ≤ cut
  · exact Or.inl ha
  · apply Or.inr
    have hlt : cut < age := Nat.lt_of_not_ge ha
    exact Nat.le_of_not_gt (fun hr => h ⟨hlt,hr⟩)

theorem eraserEarlier (aF aG jF jG : Nat) (h : aF < aG ∧ jF < jG) (a : Nat)
    (ha : a ≤ aF) : a < aG := Nat.lt_of_le_of_lt ha h.1

theorem bucketTailIncrease (base low tail tail' : Nat)
    (hb : tail < base) : low*base+tail < (low+1)*base+tail' := by
  have h : low*base+tail < low*base+base := Nat.add_lt_add_left hb _
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem graftPreserves (Dummy Old : Prop) (h : Old) : Dummy ∨ Old := Or.inr h

#print axioms eraseImpliesLaterHigher
#print axioms retainedOlderOrLower
#print axioms eraserEarlier
#print axioms bucketTailIncrease
#print axioms graftPreserves
end L1810
