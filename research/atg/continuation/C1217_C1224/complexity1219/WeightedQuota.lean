import Std

/-- Finite-prefix quota arithmetic after clearing all rational denominators.
    q is the scaled weight of 1, and mass is total issued permit weight. -/
structure QuotaState where
  done : Nat
  rem : Nat
  mass : Nat
  deriving DecidableEq, Repr

def quotaStep (q w : Nat) (issue : Bool) (s : QuotaState) : QuotaState :=
  if issue then
    if q ≤ s.rem + w then
      ⟨s.done + 1, 0, s.mass + w⟩
    else
      ⟨s.done, s.rem + w, s.mass + w⟩
  else s

def QInv (q : Nat) (s : QuotaState) : Prop :=
  s.rem < q ∧ q * s.done + s.rem ≤ s.mass ∧
    s.mass ≤ (2 * q) * s.done + s.rem

theorem quota_base (q : Nat) (hq : 0 < q) : QInv q ⟨0, 0, 0⟩ := by
  simp [QInv, hq]

theorem quota_step_valid (q w : Nat) (issue : Bool) (s : QuotaState)
    (hq : 0 < q) (hw : w ≤ q) (hinv : QInv q s) :
    QInv q (quotaStep q w issue s) := by
  rcases hinv with ⟨hrem, hlo, hhi⟩
  cases issue with
  | false =>
    simpa [quotaStep, QInv] using And.intro hrem (And.intro hlo hhi)
  | true =>
    simp only [quotaStep, if_true]
    split
    next hc =>
      change 0 < q ∧ q * (s.done + 1) + 0 ≤ s.mass + w ∧
        s.mass + w ≤ (2 * q) * (s.done + 1) + 0
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero]
      omega
    next hc =>
      change s.rem + w < q ∧ q * s.done + (s.rem + w) ≤ s.mass + w ∧
        s.mass + w ≤ (2 * q) * s.done + (s.rem + w)
      omega

def quotaRun (q : Nat) : List (Nat × Bool) → QuotaState → QuotaState
  | [], s => s
  | (w, issue) :: tail, s => quotaRun q tail (quotaStep q w issue s)

theorem quota_run_valid (q : Nat) (xs : List (Nat × Bool)) (s : QuotaState)
    (hq : 0 < q) (hw : ∀ x ∈ xs, x.1 ≤ q) (hs : QInv q s) :
    QInv q (quotaRun q xs s) := by
  induction xs generalizing s with
  | nil => simpa [quotaRun] using hs
  | cons x tail ih =>
    rw [quotaRun]
    apply ih
    · intro y hy
      exact hw y (List.mem_cons_of_mem _ hy)
    · exact quota_step_valid q x.1 x.2 s hq (hw x (by simp)) hs

theorem quota_mass_lower (q : Nat) (s : QuotaState) (hs : QInv q s) :
    q * s.done ≤ s.mass := by
  unfold QInv at hs
  omega

theorem quota_mass_upper (q : Nat) (s : QuotaState) (hs : QInv q s) :
    s.mass < (2 * q) * s.done + q := by
  unfold QInv at hs
  omega

theorem quota_mass_bounded_by_levels (q k : Nat) (s : QuotaState)
    (hs : QInv q s) (hk : s.done ≤ k) : s.mass < (2 * q) * k + q := by
  have hm := quota_mass_upper q s hs
  have hd := Nat.mul_le_mul_left (2 * q) hk
  omega

#print axioms quota_step_valid
#print axioms quota_run_valid
#print axioms quota_mass_bounded_by_levels
