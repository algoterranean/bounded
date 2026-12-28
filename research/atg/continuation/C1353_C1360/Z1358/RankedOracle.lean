import Lean

theorem rank_no_self {K : Type} (rank : K → Nat) (f : K) :
    ¬rank f < rank f := Nat.lt_irrefl _

theorem rank_no_two_cycle {K : Type} (rank : K → Nat) (f g : K)
    (h : rank g < rank f) : ¬rank f < rank g := by
  intro h'
  exact Nat.lt_irrefl _ (Nat.lt_trans h h')

theorem rank_path_bound (r : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → r (i+1) < r i) : n ≤ r 0 := by
  have h : ∀ i, i ≤ n → i + r i ≤ r 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hle : i ≤ n := by omega
      have hlt : i < n := by omega
      have hp := ih hle
      have hs := step i hlt
      omega
  have hn := h n (Nat.le_refl _)
  omega

theorem canonical_transfer {K Z : Type} (R : K → Z → Prop)
    (uniq : ∀ k x y, R k x → R k y → x = y)
    (f : K) (actual supplied : Z)
    (ha : R f actual) (hs : R f supplied) :
    actual = supplied := uniq f actual supplied ha hs

theorem rank_candidate_transfer {Z W : Type}
    (A : Z → W) (V : W → Prop) (actual supplied : Z)
    (heq : actual = supplied) (hv : V (A supplied)) :
    V (A actual) := by simpa [heq] using hv

theorem ranked_failure_hard_only
    (H Y Neg Exhaust : Prop)
    (decision : H ∨ Y ∨ Neg ∨ Exhaust)
    (notY : ¬Y) (notNeg : ¬Neg) (notExhaust : ¬Exhaust) : H := by
  rcases decision with h | y | n | e
  · exact h
  · exact False.elim (notY y)
  · exact False.elim (notNeg n)
  · exact False.elim (notExhaust e)

#print axioms rank_no_self
#print axioms rank_no_two_cycle
#print axioms rank_path_bound
#print axioms canonical_transfer
#print axioms rank_candidate_transfer
#print axioms ranked_failure_hard_only
