import Std
namespace A1258

def E : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => 2 ^ E j x

theorem tower_mono (j : Nat) {x y : Nat} (h : x ≤ y) : E j x ≤ E j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_comp (j k x : Nat) : E j (E k x) = E (j+k) x := by
  induction j with
  | zero => simp [E]
  | succ j ih => simp [E, ih, Nat.succ_add]

/-- Two spare gap units suffice even if padding increases log-star by one. -/
theorem growing_depth_safe (s S D D' : Nat) (hS : S ≤ s+1)
    (hD : 1 ≤ D) (hm : D ≤ D') (hbase : D+1 ≤ s) :
    max 1 (S-2*D') ≤ s-D := by omega

/-- Larger fixed inner argument dominates any previously chosen tower-level argument. -/
theorem tower_bound_transport (j k : Nat) (x y : Nat) (hh : k ≤ j) (hxy : x ≤ y) :
    E k (E (j-k) x) ≤ E j y := by
  rw [tower_comp, Nat.add_sub_of_le hh]
  exact tower_mono _ hxy

#print axioms tower_mono
#print axioms tower_comp
#print axioms growing_depth_safe
#print axioms tower_bound_transport
end A1258
