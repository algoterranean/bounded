import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
namespace ATG.Cancel2844
open scoped BigOperators

-- Weighted matched-syndrome block bound, no square roots or field assumption.
theorem syndrome_bound {ι : Type*} (s : Finset ι) (a b : ι → ℚ) (M : ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hM : ∀ i ∈ s, a i*b i ≤ M) :
    (∑ i ∈ s, a i*b i)^2 ≤ M*((∑ i ∈ s,a i)*(∑ i ∈ s,b i)) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => a i*b i) (f := fun i => a i^2*b i) (g := b)
    (fun i hi => mul_nonneg (sq_nonneg _) (hb i hi)) hb (fun i hi => by ring)
  have h1 : (∑ i ∈ s, a i^2*b i) ≤ M*(∑ i ∈ s,a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hM i hi) (ha i hi)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg hb)
  calc
    _ ≤ (∑ i ∈ s,a i^2*b i)*(∑ i ∈ s,b i) := h
    _ ≤ (M*(∑ i ∈ s,a i))*(∑ i ∈ s,b i) := h2
    _ = _ := by ring

-- Summing varying cuts: only a uniform bound M on block mass is needed.
theorem all_cuts {ι : Type*} (s : Finset ι) (pos total : ι → ℚ) (M N : ℚ)
    (hN : 0 ≤ N) (hpos : ∀ i ∈ s, 0 ≤ pos i)
    (hcover : N ≤ ∑ i ∈ s,pos i)
    (hterm : ∀ i ∈ s, (pos i)^2 ≤ M*total i) :
    N^2 ≤ (s.card:ℚ)*M*(∑ i ∈ s,total i) := by
  have h0 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℚ)) pos
  simp at h0
  have h1 : (∑ i ∈ s,(pos i)^2) ≤ M*(∑ i ∈ s,total i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (s.card:ℚ) by positivity)
  have h3 : N^2 ≤ (∑ i ∈ s,pos i)^2 := by
    nlinarith [Finset.sum_nonneg hpos]
  nlinarith

-- Size of the negative collision set when each input has ≤t incidences.
theorem forced_off (t M N P O Z : ℚ) (ht : 0≤t) (hM : 0≤M)
    (hbound : N^2≤t*M*(P+O)) (hP : P ≤t*N) (hO : O≤t*Z) :
    N^2≤t^2*M*(N+Z) := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hP hO) (mul_nonneg ht hM)
  nlinarith

-- q disjoint valuation pieces globally, t actual terms per cell.
theorem precision_off (q t s M N P O Z : ℚ)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hZ : 0 ≤ N+Z) (hpieces : q ≤ t*s)
    (hbound : N^2 ≤ q*M*(P+O)) (hP : P≤t*N) (hO : O≤t*Z) :
    N^2 ≤ t^2*s*M*(N+Z) := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hP hO) (mul_nonneg hq hM)
  have h2 := mul_le_mul_of_nonneg_right hpieces (mul_nonneg (mul_nonneg hM ht) hZ)
  nlinarith

#print axioms syndrome_bound
#print axioms all_cuts
#print axioms forced_off
#print axioms precision_off
end ATG.Cancel2844
