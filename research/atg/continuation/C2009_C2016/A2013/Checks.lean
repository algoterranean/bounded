import Std
namespace A2013

theorem finiteFinder {α : Type} (check : α → Prop) (out : List α)
    (h : ∃ x, x ∈ out ∧ check x) : ∃ x, check x := by
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩

theorem verifiedMask {α β : Type} (gen : α → β) (sat : α → β → Prop)
    (mask : α → Prop) (h : ∀ n, mask n → sat n (gen n)) :
    ∀ n, mask n → ∃ w, sat n w := fun n hm => ⟨gen n,h n hm⟩

theorem mergeFrontier {S W : Type} (frontier : W → S)
    (continueFrom : S → Prop) (a b : W) (h : frontier a = frontier b)
    (ha : continueFrom (frontier a)) : continueFrom (frontier b) := by simpa only [← h] using ha

theorem transitionWitness {S W : Type} (valid : W → Prop) (state : W → S)
    (next : S → W → Prop) (extend : W → W → W)
    (step : ∀ a b, valid a → next (state a) b → valid (extend a b))
    (a b : W) (ha : valid a) (hb : next (state a) b) : valid (extend a b) :=
  step a b ha hb

theorem binaryIndex (m x : Nat) (hx : x < 2^m) : 2^m ≤ 2^m+x ∧ 2^m+x < 2^(m+1) := by
  rw [Nat.pow_succ]
  omega

#print axioms verifiedMask
#print axioms mergeFrontier
#print axioms binaryIndex
end A2013
