import PaperIIDynamicLCC
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-! Ordinary degree [m] dominates any fixed-prefix polynomial elapsed
budget, using actual standard Nat binomial growth, not an engineered clock. -/
namespace ATG.PaperII.DynamicClock
open PaperI.Native ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC

-- Same explicit binomial estimate as the project OppositeModAsymptotic.
theorem eventually_coeff_pow (C D : Nat) :
    ∃ K : Nat, ∀ k≥K,C*k^D<2^k := by
  let H := 2^(D+1)*(D+1).factorial
  refine ⟨max (2*D) (H*C+1),fun k hk=>?_⟩
  have hkD : 2*D≤k := (le_max_left _ _).trans hk
  have hkC : H*C<k := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hk)
  have hkpos : 0<k := by omega
  have hchoose : k.choose (D+1)≤2^k := by
    rw [←Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hdesc := Nat.pow_sub_le_descFactorial k (D+1)
  have hhalf : k≤2*(k+1-(D+1)) := by omega
  have hlarge : H*(C*k^D)<H*2^k := by
    calc
      _ = (H*C)*k^D := by ac_rfl
      _ < k*k^D := Nat.mul_lt_mul_of_pos_right hkC (Nat.pow_pos hkpos)
      _ = k^(D+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (2*(k+1-(D+1)))^(D+1) := Nat.pow_le_pow_left hhalf _
      _ = 2^(D+1)*(k+1-(D+1))^(D+1) := mul_pow _ _ _
      _ ≤ 2^(D+1)*k.descFactorial (D+1) := Nat.mul_le_mul_left _ hdesc
      _ = H*k.choose (D+1) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; dsimp [H]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hchoose
  exact Nat.lt_of_mul_lt_mul_left hlarge

theorem degree_from_poly {I : Type} (U : Large I) (m t : I→Nat) (F : I→Word)
    (hu : ∀ K,U.mem (fun x=>K≤m x))
    (hp : ∃ C D:Nat,U.mem (fun x=>t x≤C*(m x)^D)) :
    U.mem (fun x=>0<m x ∧ t x≤((F x).length+2)^m x) := by
  rcases hp with ⟨C,D,hp⟩
  rcases eventually_coeff_pow C D with ⟨K,hK⟩
  apply U.mono _ (U.inter hp (hu (max K 1)))
  intro x hx
  have hxK : K≤m x:=Nat.le_trans (Nat.le_max_left _ _) hx.2
  have hpos : 0<m x:=Nat.le_trans (Nat.le_max_right _ _) hx.2
  have hpow : 2^m x≤((F x).length+2)^m x:=Nat.pow_le_pow_left (by omega) _
  exact ⟨hpos,Nat.le_trans hx.1 (Nat.le_trans (Nat.le_of_lt (hK _ hxK)) hpow)⟩

/-- Exact fixed-prefix budget hypothesis needed by the manuscript.
Each fixed prefix may have its own ordinary C,D, yet the same represented
degree [m] suffices; no uniform degree across the varying full list. -/
theorem native_prefix_clock {I : Type} (U : Large I) (m : I→Nat) (F : I→Word)
    (pre : I→List Spec)
    (hu : ∀ K,U.mem (fun x=>K≤m x))
    (hl : U.mem (fun x=>allLegal (pre x)))
    (hr : U.mem (fun x=>visitedReady (F x) (listTime (F x) (pre x)) (pre x)))
    (hb : ∃ C D:Nat,U.mem (fun x=>visitedBound (F x) (pre x)≤C*(m x)^D)) :
    U.mem (fun x=>0<m x ∧ listTime (F x) (pre x)≤((F x).length+2)^m x) := by
  apply degree_from_poly U m (fun x=>listTime (F x) (pre x)) F hu
  rcases hb with ⟨C,D,hb⟩
  refine ⟨C,D,?_⟩
  apply U.mono _ (U.inter hl (U.inter hr hb))
  intro x hx
  exact Nat.le_trans (actual_elapsed_bound (F x) (listTime (F x) (pre x)) (pre x) hx.1 hx.2.1) hx.2.2

#print axioms eventually_coeff_pow
#print axioms degree_from_poly
#print axioms native_prefix_clock
end ATG.PaperII.DynamicClock
