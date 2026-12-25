import PaperIVLocal1077Arrays
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-! A genuine simple cycle of a finite parent map, with no supplied
decomposition. Use the minimal-period orbit of an eventual repetition. -/
namespace ATG.PaperIVLocal1078
open Function

variable {V : Type*} [Finite V]

theorem periodic_point (p : V→V) (start : V) :
    ∃ x, 0<minimalPeriod p x := by
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat => p^[n] start)
  wlog hlt : i<j generalizing i j with w
  · exact w j i (Ne.symm hij) he.symm (by omega)
  have h : IsPeriodicPt p (j-i) (p^[i] start) := by
    change p^[j-i] (p^[i] start) = p^[i] start
    rw [← iterate_add_apply]
    have hh : j-i+i=j := by omega
    rw [hh]
    exact he.symm
  exact ⟨p^[i] start,minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts (by omega) h)⟩

theorem simple_cycle (p : V→V) (start : V) :
    ∃ n : Nat, 0<n ∧ ∃ xs : Nat→V,
      (∀ i<n, p (xs i)=xs (i+1)) ∧ xs n=xs 0 ∧
      (∀ i j, i<n → j<n → xs i=xs j → i=j) := by
  obtain ⟨r,hr⟩ := periodic_point p start
  let n := minimalPeriod p r
  refine ⟨n,hr,fun i => p^[i] r,?_,?_,?_⟩
  · intro i hi
    exact (iterate_succ_apply' p i r).symm
  · exact iterate_minimalPeriod
  · intro i j hi hj he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp he

#print axioms periodic_point
#print axioms simple_cycle
end ATG.PaperIVLocal1078
