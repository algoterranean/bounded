import Std

theorem repeatThreshold (N a b B : Nat) (h : N * a ≥ min B b) :
    min B b ≤ N*a := h

theorem pairThreshold (a b c : Nat)
    (ha : 2*a ≥ c) (hb : 2*b ≥ c) : a+b ≥ c := by omega

theorem sumScale (N c : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, c ≤ N*x) :
    xs.length*c ≤ N*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, c ≤ N*y := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih hxs
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul, Nat.mul_add]
    omega

theorem sumThreshold (N c : Nat) (xs : List Nat)
    (hn : 0 < N) (hlen : xs.length = N)
    (h : ∀ x ∈ xs, c ≤ N*x) :
    c ≤ xs.sum := by
  have hs := sumScale N c xs h
  rw [hlen] at hs
  exact Nat.le_of_mul_le_mul_left hs hn

#print axioms sumThreshold
#print axioms sumScale
