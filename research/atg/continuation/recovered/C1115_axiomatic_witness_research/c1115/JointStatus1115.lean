import Lean
namespace JointStatus1115

def total {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

theorem mono {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total]
    omega

theorem constant {A : Type} (xs : List A) (n : Nat) :
    total xs (fun _ => n) = xs.length*n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.length_cons, Nat.succ_mul]
    omega

theorem scale {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    total xs (fun x => k*f x) = k*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, Nat.mul_add]

/-- Each fixed transcript only covers W computational inputs, and at a
covered input at most P/2^k theory profiles can identify k facts.
The weights k may depend arbitrarily on BOTH the input and transcript.
No hypothesis of local per-instance decoding appears. -/
theorem joint_weighted_bound {A C : Type} (xs : List A) (cs : List C)
    (count bits : C → A → Nat) (good : C → A → Bool) (P W : Nat)
    (fiber : ∀ c ∈ cs, ∀ x ∈ xs,
      count c x * 2^(bits c x) ≤ if good c x then P else 0)
    (cover : ∀ c ∈ cs, total xs (fun x => if good c x then 1 else 0) ≤ W) :
    total cs (fun c => total xs (fun x => count c x*2^(bits c x)))
      ≤ cs.length*(P*W) := by
  have per : ∀ c ∈ cs, total xs (fun x => count c x*2^(bits c x)) ≤ P*W := by
    intro c hc
    have h1 := mono xs (fun x => count c x * 2^(bits c x))
      (fun x => P * (if good c x then 1 else 0)) (by
        intro x hx
        have h := fiber c hc x hx
        by_cases hg : good c x = true
        · simpa [hg] using h
        · simpa [hg] using h)
    rw [scale] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left P (cover c hc))
  have hb := mono cs (fun c => total xs (fun x => count c x*2^(bits c x))) (fun _ => P*W) per
  rwa [constant] at hb

theorem status_threshold {A C : Type} (xs : List A) (cs : List C)
    (count bits : C → A → Nat) (k : Nat)
    (hk : ∀ c ∈ cs, ∀ x ∈ xs, count c x >0 → k≤bits c x) :
    2^k * total cs (fun c => total xs (count c))
      ≤ total cs (fun c => total xs (fun x => count c x*2^(bits c x))) := by
  rw [← scale]
  apply mono
  intro c hc
  rw [← scale]
  apply mono
  intro x hx
  by_cases hn : count c x = 0
  · simp [hn]
  · have hbits := hk c hc x hx (by omega)
    have hp : 2^k ≤ 2^(bits c x) := Nat.pow_le_pow_right (by decide) hbits
    rw [Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left _ hp

#print axioms joint_weighted_bound
#print axioms status_threshold
end JointStatus1115
