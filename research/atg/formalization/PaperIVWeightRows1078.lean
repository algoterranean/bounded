import PaperIVParsimonious1077
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
namespace ATG.PaperIVCoordinate1077
open scoped BigOperators
/-! Actual literal finite decimal row coding. Each row describes one item;
the selected weighted sum is exactly the code of the column totals.
The base is fixed and the no-carry hypothesis is explicit. -/

def digitCode {k : ℕ} (r : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, r i * 10^i.val

theorem digitCode_list {k : ℕ} (r : Fin k → ℕ) :
    digitCode r = encodeDigits 10 (List.ofFn r) := by
  induction k with
  | zero => simp [digitCode, encodeDigits]
  | succ k ih =>
    rw [digitCode, Fin.sum_univ_succ, List.ofFn_succ, encodeDigits]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [← ih (fun i => r i.succ), digitCode, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem digitCode_injective_bounded {k : ℕ} {r s : Fin k → ℕ}
    (hr : ∀ i, r i < 10) (hs : ∀ i, s i < 10)
    (h : digitCode r = digitCode s) : r = s := by
  rw [digitCode_list,digitCode_list] at h
  apply List.ofFn_injective
  apply positional_unique (by decide) _ _ (by simp) _ _ h
  · intro d hd
    rcases List.mem_ofFn.mp hd with ⟨i,rfl⟩
    exact hr i
  · intro d hd
    rcases List.mem_ofFn.mp hd with ⟨i,rfl⟩
    exact hs i

def totalColumns {k l : ℕ} (rows : Fin l → Fin k → ℕ)
    (p : Fin l → Bool) (j : Fin k) : ℕ :=
  ∑ i : Fin l, if p i then rows i j else 0

def rowWeight {k l : ℕ} (rows : Fin l → Fin k → ℕ) (i : Fin l) : ℕ :=
  digitCode (rows i)

def selectedWeight {k l : ℕ} (rows : Fin l → Fin k → ℕ)
    (p : Fin l → Bool) : ℕ :=
  ∑ i : Fin l, if p i then rowWeight rows i else 0

theorem selection_code_eq {k l : ℕ} (rows : Fin l → Fin k → ℕ) (p : Fin l → Bool) :
    selectedWeight rows p = digitCode (totalColumns rows p) := by
  simp only [selectedWeight,rowWeight,digitCode,totalColumns,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i = true
  · simp [h]
  · simp [Bool.eq_false_of_not_eq_true h]

/-- Literal per-column equality is equivalent to the single subset-sum
equality, when every possible selected column stays below ten. -/
theorem weight_iff_columns {k l : ℕ} (rows : Fin l → Fin k → ℕ)
    (p : Fin l → Bool) (target : Fin k → ℕ)
    (ht : ∀ j, target j < 10) (hp : ∀ j, totalColumns rows p j < 10) :
    selectedWeight rows p = digitCode target ↔ ∀ j, totalColumns rows p j = target j := by
  rw [selection_code_eq]
  constructor
  · intro h j
    exact congrFun (digitCode_injective_bounded hp ht h) j
  · intro h
    exact congrArg digitCode (funext h)

theorem digitCode_lt {k : ℕ} (r : Fin k → ℕ) (h : ∀ j, r j < 10) :
    digitCode r < 10^k := by
  induction k with
  | zero => simp [digitCode]
  | succ k ih =>
    rw [digitCode_list,List.ofFn_succ,encodeDigits,← digitCode_list]
    have hh := ih (fun i => r i.succ) (fun i => h i.succ)
    rw [pow_succ]
    have hh0 := h 0
    omega

#print axioms digitCode_list
#print axioms digitCode_injective_bounded
#print axioms selection_code_eq
#print axioms weight_iff_columns
#print axioms digitCode_lt
end ATG.PaperIVCoordinate1077
