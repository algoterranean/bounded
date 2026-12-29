import Std

theorem clippedStrict (B T t : Nat)
    (ht : t ≤ T) (hslow : min B T < t) : B < t := by
  by_cases h : B ≤ T
  · simpa [Nat.min_eq_left h] using hslow
  · have h' : T ≤ B := Nat.le_of_not_ge h
    have x : T < t := by simpa [Nat.min_eq_right h'] using hslow
    exact False.elim (Nat.not_lt_of_ge ht x)

theorem cofinalNoBound (Family : Type) (len : Family → Nat)
    (cof : ∀ B, ∃ h, B < len h) :
    ¬ ∃ B, ∀ h, len h ≤ B := by
  intro hb
  obtain ⟨B,hB⟩ := hb
  obtain ⟨h,hh⟩ := cof B
  exact Nat.not_lt_of_ge (hB h) hh

theorem graphComplement (A : Type) (Q : A → Prop) (f : A → Nat) (h : Nat)
    (total : ∃ z, Q z)
    (unique : ∀ x y, Q x → Q y → f x = f y) :
    (¬ ∃ z, Q z ∧ f z = h) ↔ ∃ z, Q z ∧ f z ≠ h := by
  constructor
  · intro hn
    obtain ⟨z,hz⟩ := total
    exact ⟨z,hz,fun H => hn ⟨z,hz,H⟩⟩
  · intro H H'
    obtain ⟨z,hz,hne⟩ := H
    obtain ⟨w,hw,he⟩ := H'
    exact hne ((unique z w hz hw).trans he)

theorem growth (t : Nat → Nat) (m N : Nat)
    (start : 1 ≤ t 0)
    (step : ∀ i, i < N → m * t i ≤ t (i+1)) : m^N ≤ t N := by
  have hrec : ∀ n, n ≤ N → m^n ≤ t n := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih =>
      intro hn
      have hlt : n < N := Nat.lt_of_succ_le hn
      calc
        m^(n+1) = m * m^n := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ m * t n := Nat.mul_le_mul_left m (ih (Nat.le_of_lt hlt))
        _ ≤ t (n+1) := step n hlt
  exact hrec N (Nat.le_refl _)

theorem cappedPathImpossible (t : Nat → Nat) (m N T : Nat)
    (start : 1 ≤ t 0)
    (step : ∀ i,i<N → m*t i≤t (i+1))
    (cap : t N ≤ T) (large : T < m^N) : False :=
  Nat.not_lt_of_ge (Nat.le_trans (growth t m N start step) cap) large

#print axioms clippedStrict
#print axioms cofinalNoBound
#print axioms graphComplement
#print axioms growth
#print axioms cappedPathImpossible
