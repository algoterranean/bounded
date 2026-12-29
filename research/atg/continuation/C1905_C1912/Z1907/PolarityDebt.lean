import Std
namespace Z1907

/-- A signed debt on an actual reified guard excludes that polarity pack. -/
theorem debt_blocks_pack {A W : Type} (Guard : A → Prop)
    (Pack : A → W → Prop) (ValDebt : W → Prop)
    (lift : ∀ b d, Guard b → Pack b d → ValDebt d)
    (safe : ∀ d, ¬ ValDebt d) (b : A) (d : W)
    (hp : Pack b d) : ¬ Guard b := by
  intro hg
  exact safe d (lift b d hg hp)

/-- Every debt witness whose guard differs from the proposed repair mask
    must expose a genuinely different branch at some coordinate. -/
theorem guard_mismatch {I : Type} (B : (I → Bool) → Bool)
    (s t : I → Bool) (hs : B s = true) (ht : B t = false) :
    ∃ i, s i ≠ t i := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : s = t := by
    funext i
    apply Classical.byContradiction
    intro hi
    exact hn ⟨i,hi⟩
  rw [h,ht] at hs
  cases hs

/-- Mismatched binary branch yields one of the two exact failure modes:
    fresh base-signature demand or hidden positive preimage demand. -/
theorem mismatch_kind (s t : Bool) (h : s ≠ t) :
    (s = false ∧ t = true) ∨ (s = true ∧ t = false) := by
  cases s <;> cases t <;> simp_all

/-- Chain debt: demanding a true initial polarity and every forward
    implication precludes a false final polarity. -/
theorem chain_true (n : Nat) (a : Nat → Bool)
    (h0 : a 0 = true) (h : ∀ i, i < n → a i = true → a (i+1) = true) :
    a n = true := by
  induction n with
  | zero => exact h0
  | succ n ih =>
      apply h n (Nat.lt_succ_self n)
      exact ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))

/-- Removing one implication permits threshold repair: true below cut,
    false above cut, every other adjacent implication still holds. -/
theorem threshold_chain (cut i : Nat) (hne : i ≠ cut) :
    decide (i ≤ cut) = true → decide (i+1 ≤ cut) = true := by
  simp
  intro hi
  omega

#print axioms debt_blocks_pack
#print axioms guard_mismatch
#print axioms mismatch_kind
#print axioms chain_true
#print axioms threshold_chain
end Z1907
