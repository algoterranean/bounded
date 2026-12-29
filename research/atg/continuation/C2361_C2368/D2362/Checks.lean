import Std
namespace D2362
-- Units scaled by 8/τ. Estimate threshold 6, true density 8.
theorem denseAccept (p e : Nat) (hp : 8 ≤ p)
    (err : p ≤ e+1) : 6 ≤ e := by omega
theorem acceptDense (p e : Nat) (he : 6 ≤ e)
    (err : e ≤ p+1) : 5 ≤ p := by omega
theorem belowReject (p e : Nat) (hp : p < 4)
    (err : e ≤ p+1) : ¬ 6 ≤ e := by omega
theorem monotoneHeavy (a b threshold : Nat) (h : a ≤ b)
    (heavy : threshold ≤ a) : threshold ≤ b := by omega
theorem recordReject (K : Nat → Nat) (seen : Nat → Nat → Prop)
    (n s : Nat) (hs : s < n) (disc : seen n s) (same : K n ≤ K s) :
    ¬ (∀ x, x < n → seen n x → K x < K n) := by
  intro h
  have h' := h s hs disc
  omega
theorem currentFalse (D : Nat → Bool) (n : Nat) (h : D n = false) :
    ¬ (D n = true ∧ True) := by simp [h]
#print axioms denseAccept
#print axioms acceptDense
#print axioms belowReject
#print axioms monotoneHeavy
#print axioms recordReject
#print axioms currentFalse
end D2362
