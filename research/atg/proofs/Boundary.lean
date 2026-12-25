import Std
namespace TrackA

-- Abstract prefix-copy arithmetic in PI-35, allowing for clock clipping.
theorem repair_time (N n ell c : Nat) (long : N < n)
    (kept : ell ≤ N) (loss : N ≤ ell + 32) :
    ell+1 ≤ min ((n+2)*(n+2)) (N+2+c) ∧
    min ((n+2)*(n+2)) (N+2+c) ≤ ell+1+(33+c) := by
  have h := Nat.mul_le_mul_left (n+2) (show 1 ≤ n+2 by omega)
  rw [Nat.mul_one] at h
  omega

theorem timer_budget (N n k s : Nat) (long : N < n) (slow : k ≤ s)
    (fit : k ≤ N+1) :
    N+2+k ≤ min ((n+2)*(n+2)) (N+2+s) ∧ N+3+k ≤ (n+2)*(n+2) := by
  have h := Nat.mul_le_mul_left (n+2) (show 2 ≤ n+2 by omega)
  omega

theorem delta_window (start pos i d : Nat) (room : i < d)
    (left : start ≤ pos + i) (right : pos ≤ start+i)
    (next : Nat) (unit₁ : next ≤ pos+1) (unit₂ : pos ≤ next+1) :
    start ≤ next+(i+1) ∧ next ≤ start+(i+1) ∧ start-d ≤ next ∧ next ≤ start+d := by
  omega

-- Abstract PI-38 projection. Actual tableau and theory reductions are separate.
theorem long_to_run {E Y P : Type} (n : Y → Nat) (f : Nat → Nat)
    (good : Y → Prop) (negative : E → Y → Prop) (trace : E → Y → Nat → P → Prop)
    (div : ∀ a, ∃ b, ∀ x, x ≥ b → f x ≥ a)
    (long : ∀ e b, ∃ y p, n y ≥ b ∧ good y ∧ trace e y (f (n y)) p ∧ negative e y) :
    ∀ e a, ∃ y t p, good y ∧ t ≥ a ∧ trace e y t p := by
  intro e a
  obtain ⟨b,h⟩ := div a
  obtain ⟨y,p,k,g,r,_⟩ := long e b
  exact ⟨y, f (n y), p, g, h (n y) k, r⟩

#print axioms repair_time
#print axioms timer_budget
#print axioms delta_window
#print axioms long_to_run
end TrackA
