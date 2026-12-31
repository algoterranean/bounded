import Mathlib.Data.Nat.Basic
import Std.Tactic
namespace ROOT3599
def tower : Nat → Nat → Nat
  | 0, x => x
  | h+1, x => 2 ^ tower h x

theorem tower_mono (h : Nat) {a b : Nat} (hab : a ≤ b) :
    tower h a ≤ tower h b := by
  induction h with
  | zero => exact hab
  | succ h ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_commute_two (h s : Nat) :
    tower h (2^s) = 2^(tower h s) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [tower, ih]

/-- Reindexing a finite sequence of polynomial coordinate changes costs
only multiplication of the exterior exponents, not another tower level. -/
theorem tower_reindex (h s a b : Nat) :
    tower h ((s^a)^b) = tower h (s^(a*b)) := by
  rw [Nat.pow_mul]

def stageLog (h s c : Nat) : Nat := tower h (s^c)
def degree (h s : Nat) : Nat := tower (h+1) s

theorem stage_under_degree (h s c : Nat) (hs : s^c ≤ 2^s) :
    stageLog h s c ≤ degree h s := by
  unfold stageLog degree
  change tower h (s^c) ≤ 2^(tower h s)
  rw [← tower_commute_two h s]
  exact tower_mono h hs

theorem physical_clock_bound (h s c t n : Nat)
    (hs : s^c ≤ 2^s) (ht : t ≤ 2 ^ stageLog h s c) :
    t ≤ (n+2)^degree h s := by
  apply le_trans ht
  apply le_trans (Nat.pow_le_pow_right (by decide) (stage_under_degree h s c hs))
  exact Nat.pow_le_pow_left (by omega) _

/-- Even the output and oracle simulator costs can be counted together. -/
theorem total_work_bound {a b c d : Nat}
    (ha : a ≤ 2^c) (hb : b ≤ 2^d) :
    a*b ≤ 2^(c+d) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

#print axioms tower_mono
#print axioms tower_commute_two
#print axioms tower_reindex
#print axioms stage_under_degree
#print axioms physical_clock_bound
#print axioms total_work_bound
end ROOT3599
