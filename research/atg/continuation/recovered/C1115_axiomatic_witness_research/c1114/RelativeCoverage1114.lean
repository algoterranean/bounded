import Lean
namespace RelativeCoverage1114

def total {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

theorem total_mono {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h0 := h x (by simp)
    have htail := ih (fun y hy => h y (by simp [hy]))
    simp only [total]
    omega

theorem total_const {A : Type} (xs : List A) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.length_cons, Nat.succ_mul]
    omega

theorem total_add {A : Type} (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih]
    omega

theorem total_scale {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, Nat.mul_add]

theorem total_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have h := total_const ys 0
    simp only [Nat.mul_zero] at h
    simpa [total] using h.symm
  | cons x xs ih =>
    simp only [total, ih, total_add]

/-- Pointwise half coverage implies some seed covers half of any supplied subset.
No uniformity assumption on the subset or the success events. -/
theorem relative_half {A B : Type} (xs : List A) (seeds : List B)
    (hs : 0 < seeds.length) (good : A → B → Bool)
    (point : ∀ x ∈ xs, seeds.length ≤ 2 * total seeds (fun s => if good x s then 1 else 0)) :
    ∃ s ∈ seeds, xs.length ≤ 2 * total xs (fun x => if good x s then 1 else 0) := by
  classical
  let f : A → B → Nat := fun x s => if good x s then 1 else 0
  have he := total_mono xs (fun _ => seeds.length) (fun x => 2*total seeds (f x)) point
  rw [total_const, total_scale, total_swap] at he
  by_cases h : ∃ s ∈ seeds, xs.length ≤ 2 * total xs (fun x => f x s)
  · exact h
  · have hh : ∀ s ∈ seeds, 2*total xs (fun x => f x s) < xs.length := by
      intro s hm
      by_cases hle : xs.length ≤ 2*total xs (fun x => f x s)
      · exact False.elim (h ⟨s,hm,hle⟩)
      · omega
    have hx : 0 < xs.length := by
      cases seeds with
      | nil => simp at hs
      | cons s ss =>
        have g := hh s (by simp)
        omega
    have hh' := total_mono seeds (fun s => 2*total xs (fun x => f x s)) (fun _ => xs.length-1)
      (fun s hm => by
        have h1 := hh s hm
        change 2 * total xs (fun x => f x s) ≤ xs.length-1
        omega)
    rw [total_scale, total_const] at hh'
    have hc := Nat.mul_lt_mul_of_pos_left (show xs.length-1<xs.length by omega) hs
    rw [Nat.mul_comm xs.length seeds.length] at he
    omega

/-- Relative seed averaging combined with a universal rank cap on each seed's
agreement subset. -/
theorem relative_rank_cap {A B : Type} (xs : List A) (seeds : List B)
    (hs : 0 < seeds.length) (good : A → B → Bool) (cap : Nat)
    (point : ∀ x ∈ xs, seeds.length ≤ 2 * total seeds (fun s => if good x s then 1 else 0))
    (rankcap : ∀ s ∈ seeds, total xs (fun x => if good x s then 1 else 0) ≤ cap) :
    xs.length ≤ 2*cap := by
  obtain ⟨s,hm,hg⟩ := relative_half xs seeds hs good point
  have hh := rankcap s hm
  omega

#print axioms total_swap
#print axioms relative_half
#print axioms relative_rank_cap
end RelativeCoverage1114
