import Std
set_option autoImplicit false
namespace Cycle1186

def strokesOK (k : Nat) : List Nat → Prop
  | [] => True
  | a::xs => k ≤ a ∧ strokesOK (k+1) xs

theorem strokes_triangular (xs : List Nat) (k : Nat) (h : strokesOK k xs) :
    xs.length * (2*k+xs.length) ≤ 2*xs.sum + xs.length := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    rcases h with ⟨ha,hx⟩
    have hb := ih (k+1) hx
    simp only [List.length_cons,List.sum_cons] at *
    have hid : (xs.length + 1) * (2*k + (xs.length + 1)) =
      xs.length * (2*(k+1)+xs.length) + 2*k + 1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    rw [hid]
    omega

theorem unary_width (xs : List Nat) (n : Nat)
    (h : strokesOK 1 xs) (hsize : xs.sum ≤ n) :
    xs.length*xs.length ≤ 2*n := by
  have hh := strokes_triangular xs 1 h
  simp only [Nat.mul_add, Nat.reduceMul] at hh
  omega

-- A binary prefix threshold can be protected using any uniform bit budget
-- dominated by the smallest possible inclusive clock.
theorem prefix_budget (n s t b : Nat) (h : t ≤ 2^b) (hb : b ≤ s) :
    t ≤ (n+2)^s :=
  Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by omega) hb)
    (Nat.pow_le_pow_left (by omega) s))

theorem beyond_prefix (N n : Nat) (ok : Nat → Prop)
    (hp : ∀ x, x ≤ N → ok x) (bad : ¬ ok n) : N < n :=
  Nat.lt_of_not_ge (fun hn => bad (hp n hn))

theorem long_overhead (N n s c R t : Nat)
    (hn : N < n) (hc : c ≤ s) (hR : R ≤ (N+2)^(s-c))
    (ht : t ≤ R*(n+2)^c) : t ≤ (n+2)^s := by
  calc
    t ≤ R*(n+2)^c := ht
    _ ≤ (N+2)^(s-c)*(n+2)^c := Nat.mul_le_mul_right _ hR
    _ ≤ (n+2)^(s-c)*(n+2)^c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^s := by rw [← Nat.pow_add,show s-c+c=s by omega]

theorem compact_budget_impossible (N n s c R t : Nat)
    (hn : N < n) (hc : c ≤ s) (ht : t ≤ R*(n+2)^c)
    (bad : (n+2)^s < t) : (N+2)^(s-c) < R := by
  by_cases hR : R ≤ (N+2)^(s-c)
  · exact False.elim (Nat.not_lt_of_ge (long_overhead N n s c R t hn hc hR ht) bad)
  · omega

theorem square_scale (N s c b : Nat)
    (hN : (2^b)^2 ≤ N+2) :
    2^(2*b*(s-c)) ≤ (N+2)^(s-c) := by
  rw [Nat.mul_comm 2 b, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left hN _

#print axioms strokes_triangular
#print axioms unary_width
#print axioms prefix_budget
#print axioms beyond_prefix
#print axioms long_overhead
#print axioms compact_budget_impossible
#print axioms square_scale
end Cycle1186
