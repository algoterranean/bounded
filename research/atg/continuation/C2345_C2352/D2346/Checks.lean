import Std
namespace D2346

-- Capped replay returns the same actual witness at every larger cap.
theorem nested_success {W : Type} (Val : W → Prop) (h : Nat → Nat → Option W)
    (stable : ∀ a b n w, a ≤ b → h a n = some w → h b n = some w)
    (a b n : Nat) (hab : a ≤ b) (hit : ∃ w, h a n = some w ∧ Val w) :
    ∃ w, h b n = some w ∧ Val w := by
  obtain ⟨w,hw,hv⟩ := hit
  exact ⟨w,stable a b n w hab hw,hv⟩

theorem nonempty_tail (A : Nat → Nat → Prop)
    (mono : ∀ a b n, a ≤ b → A a n → A b n)
    (a b n : Nat) (ha : A a n) (hab : a ≤ b) : ∃ z, A b z :=
  ⟨n,mono a b n hab ha⟩

theorem local_negative_safe (Neg Hit ActualVal Q : Prop)
    (hmatch : ActualVal → Hit) (compat : Neg → ¬Hit)
    (hno : Neg → ¬ActualVal → Q) (hn : Neg) : Q :=
  hno hn (fun hv => compat hn (hmatch hv))

theorem early_fixed_prefix (a b cap : Nat) (h : a ≤ b) (hc : b ≤ cap) : a ≤ cap :=
  Nat.le_trans h hc

theorem count_majorant (a b c : Nat) (ha : a ≤ c) : a ≤ max b c :=
  Nat.le_trans ha (Nat.le_max_right b c)

theorem finite_mask_step (S T : Nat → Prop) (h : ∀ n, T n → S n)
    (safe : ∀ n, S n → True) : ∀ n, T n → True := fun n hn => safe n (h n hn)

#print axioms nested_success
#print axioms nonempty_tail
#print axioms local_negative_safe
#print axioms early_fixed_prefix
#print axioms count_majorant
#print axioms finite_mask_step
end D2346
