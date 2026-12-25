import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.ZMod.Basic

/-! Actual no-wrap polynomial coordinates of products of binomials, PI997.
Subset choices are indexed, even when weights repeat. The list of sums is
an exponential semantic enumeration, not a polynomial-time algorithm.
The field degree, hardness reductions, and witnessing consequences are
separate from the algebraic identity checked here. -/
namespace ATG.PaperIVCoordinate1077
open Polynomial

def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | w :: ws => subsetSums ws ++ (subsetSums ws).map (w + ·)

def subsetCount (ws : List ℕ) (b : ℕ) : ℕ :=
  ((subsetSums ws).filter (· == b)).length

noncomputable def generating {R : Type*} [CommSemiring R] (ws : List ℕ) : R[X] :=
  (ws.map fun w => 1 + X ^ w).prod

theorem subsetSums_length (ws : List ℕ) :
    (subsetSums ws).length = 2 ^ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [subsetSums, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

theorem sum_le_total (ws : List ℕ) {b : ℕ} (hb : b ∈ subsetSums ws) :
    b ≤ ws.sum := by
  induction ws generalizing b with
  | nil => simpa [subsetSums] using hb
  | cons w ws ih =>
    simp only [subsetSums, List.mem_append, List.mem_map] at hb
    rcases hb with h | ⟨a, ha, rfl⟩
    · exact (ih h).trans (by simp)
    · simpa using Nat.add_le_add_left (ih ha) w

theorem generating_expand {R : Type*} [CommSemiring R] (ws : List ℕ) :
    generating (R := R) ws = ((subsetSums ws).map fun b => (X : R[X]) ^ b).sum := by
  induction ws with
  | nil => simp [generating, subsetSums]
  | cons w ws ih =>
    change (1 + X^w) * generating ws = _
    rw [ih]
    simp only [subsetSums, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      add_mul, one_mul]
    rw [← List.sum_map_mul_left]
    simp only [pow_add]

theorem sum_indicator_count {R : Type*} [Semiring R] (l : List ℕ) (b : ℕ) :
    (l.map fun a => if b = a then (1 : R) else 0).sum =
      (((l.filter (· == b)).length : ℕ) : R) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = b
    · subst a
      simp [ih, Nat.cast_succ, add_comm]
    · have h' : b ≠ a := Ne.symm h
      simp [h, h', ih]

/-- This coefficient counts indexed subsets, with repetitions preserved. -/
theorem coefficient_is_count {R : Type*} [CommSemiring R] (ws : List ℕ) (b : ℕ) :
    (generating (R := R) ws).coeff b = (subsetCount ws b : R) := by
  rw [generating_expand, coeff_list_sum_map]
  simp only [coeff_X_pow]
  exact sum_indicator_count (subsetSums ws) b

theorem generating_natDegree_le {R : Type*} [CommSemiring R] (ws : List ℕ) :
    (generating (R := R) ws).natDegree ≤ ws.sum := by
  induction ws with
  | nil => simp [generating]
  | cons w ws ih =>
    change ((1 + X^w) * generating ws : R[X]).natDegree ≤ w + ws.sum
    apply (natDegree_mul_le).trans
    apply Nat.add_le_add _ ih
    exact (natDegree_add_le _ _).trans (by simpa using natDegree_X_pow_le (R := R) w)

theorem generating_no_wrap {R : Type*} [CommRing R] [Nontrivial R]
    (ws : List ℕ) (M : ℕ) (a : R) (hM : ws.sum < M) :
    generating (R := R) ws %ₘ (X^M - C a) = generating ws := by
  have hp : (X^M - C a : R[X]).Monic := monic_X_pow_sub_C a (by omega)
  apply (modByMonic_eq_self_iff hp).mpr
  have hd : (X^M - C a : R[X]).natDegree = M := natDegree_X_pow_sub_C
  rw [degree_eq_natDegree hp.ne_zero, hd]
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast ((generating_natDegree_le (R := R) ws).trans_lt hM))

/-- Fixed characteristic, actual residue in a no-wrap monogenic quotient.
The vanishing test is the counting-residue test, not a generic identity test. -/
theorem quotient_coefficient_is_count {p : ℕ} [Fact p.Prime]
    (ws : List ℕ) (M b : ℕ) (a : ZMod p) (hM : ws.sum < M) :
    (generating (R := ZMod p) ws %ₘ (X^M - C a)).coeff b =
      (subsetCount ws b : ZMod p) := by
  rw [generating_no_wrap ws M a hM, coefficient_is_count]

#print axioms subsetSums_length
#print axioms sum_le_total
#print axioms generating_expand
#print axioms sum_indicator_count
#print axioms coefficient_is_count
#print axioms generating_natDegree_le
#print axioms generating_no_wrap
#print axioms quotient_coefficient_is_count
end ATG.PaperIVCoordinate1077
