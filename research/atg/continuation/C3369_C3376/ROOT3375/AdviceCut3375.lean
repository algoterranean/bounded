import Mathlib.Data.Nat.Log
set_option maxHeartbeats 1000000
namespace Root3375

def padTarget (g n : Nat) : Nat := g + ((n % 24 + 24 - g % 24) % 24)

theorem padTarget_bounds (g n : Nat) :
    g ≤ padTarget g n ∧ padTarget g n < g + 24 := by
  unfold padTarget
  have h := Nat.mod_lt (n % 24 + 24 - g % 24) (by decide : 0 < 24)
  omega

theorem padTarget_residue (g n : Nat) :
    padTarget g n % 24 = n % 24 := by
  unfold padTarget
  have hg := Nat.mod_lt g (by decide : 0 < 24)
  have hn := Nat.mod_lt n (by decide : 0 < 24)
  rw [Nat.add_mod]
  omega

theorem padded_exact_multiple {g n : Nat} (h : n ≤ g) :
    ∃ k : Nat, padTarget g n = n + 24*k := by
  let t := padTarget g n
  have ht : n ≤ t := h.trans (padTarget_bounds g n).1
  have hr : t % 24 = n % 24 := padTarget_residue g n
  refine ⟨(t-n)/24, ?_⟩
  change t = n + 24*((t-n)/24)
  omega

theorem ordinary_pad_bound {g n : Nat} (hg : g ≤ n^2) :
    padTarget g n < n^2 + 24 := by
  exact lt_of_lt_of_le (padTarget_bounds g n).2 (Nat.add_le_add_right hg 24)

theorem square_grid (a j : Nat) :
    a^(2^(j+1)) = (a^(2^j))^2 := by
  rw [Nat.pow_succ 2 j, Nat.pow_mul]

-- Factors in a quasi-polynomial bound can be absorbed by one exterior
-- increase in the exponent of the logarithmic scale.
theorem scale_absorb {l C k : Nat} (hl : 2 ≤ l) (hc : C ≤ l) :
    C*l^k ≤ l^(k+1) := by
  rw [Nat.pow_succ]
  calc
    C*l^k ≤ l*l^k := Nat.mul_le_mul_right _ hc
    _ = l^k*l := Nat.mul_comm _ _

theorem scale_compose (l k c : Nat) : (l^k)^c = l^(k*c) := by
  exact (Nat.pow_mul l k c).symm

theorem cut_time_bound {n d t exponent : Nat}
    (hn : 2 ≤ n+2) (ht : t ≤ 2^exponent) (he : exponent ≤ d) :
    t ≤ (n+2)^d := by
  calc
    t ≤ 2^exponent := ht
    _ ≤ 2^d := Nat.pow_le_pow_right (by decide) he
    _ ≤ (n+2)^d := Nat.pow_le_pow_left hn d

#print axioms padTarget_bounds
#print axioms padTarget_residue
#print axioms padded_exact_multiple
#print axioms ordinary_pad_bound
#print axioms square_grid
#print axioms scale_absorb
#print axioms scale_compose
#print axioms cut_time_bound
end Root3375
