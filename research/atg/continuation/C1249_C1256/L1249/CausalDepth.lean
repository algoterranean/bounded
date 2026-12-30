import Std
namespace CycleL1249
theorem qualifies_for_search (L p t k : Nat)
    (hbudget : p + k ≤ L) (hlog : t + 1 ≤ 2^k) :
    t + 1 ≤ 2^(L - p) := by
  have h : k ≤ L-p := by omega
  exact Nat.le_trans hlog (Nat.pow_le_pow_right (by omega) h)
theorem no_excludes_qualifying
    {Witness Program : Type}
    (valid : Witness → Prop) (length : Program → Nat)
    (produces : Program → Nat → Witness → Prop) (L : Nat)
    (no : ∀ p t w, length p ≤ L → t+1 ≤ 2^(L-length p) →
      produces p t w → ¬ valid w)
    (p : Program) (t k : Nat) (w : Witness)
    (good : valid w) (run : produces p t w)
    (hlog : t+1 ≤ 2^k) :
    L < length p + k := by
  by_cases h : length p + k ≤ L
  · have hp : length p ≤ L := by omega
    exact False.elim (no p t w hp (qualifies_for_search L (length p) t k h hlog) run good)
  · omega
theorem layer_budget (L p : Nat) (h : p ≤ L) :
    2^p * 2^(L-p) = 2^L := by
  rw [← Nat.pow_add]
  congr 1
  omega
theorem short_help_excluded (L m h k : Nat)
    (hbudget : m+h+k ≤ L) (hard : L < m+h+k) : False := by omega
#print axioms qualifies_for_search
#print axioms no_excludes_qualifying
#print axioms layer_budget
#print axioms short_help_excluded
end CycleL1249
