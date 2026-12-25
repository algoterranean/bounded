import PaperIVBalancedSelectedOptimal1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1080
open ATG.StandardV0
set_option maxHeartbeats 2000000

/-- Direct decoding of selected-output non-improvement to the original
finite LOC cost inequality; precise standard circuit-output interface is
a premise, rather than a claim that arbitrary gates compute L. -/
theorem selected_standard_loc_optimal {n k l w : Nat} (L : LOC n k l w) (x : Fin n→Bool)
    (r : stdCanonical.Num) (s : SEnv stdCanonical) (W : stdCanonical.Str)
    (ha:∀ i<w, costAt stdCanonical r i (nv stdCanonical 2) s W↔(L.cost (L.next x)).getD i false=true)
    (hb:∀ i<w, costAt stdCanonical r i stdCanonical.one s W↔(L.cost x).getD i false=true) :
    ¬SelectedLess stdCanonical r w s W↔L.optimal x := by
  obtain ⟨A,hA,hAe⟩:=collect_cost_output stdCanonical std_satisfies_V0 r w (nv stdCanonical 2) s W
  obtain ⟨B,hB,hBe⟩:=collect_cost_output stdCanonical std_satisfies_V0 r w stdCanonical.one s W
  have hEq : ∀ i,strict stdCanonical i w→(stdCanonical.bit i A↔costAt stdCanonical r i (nv stdCanonical 2) s W) ∧
      (stdCanonical.bit i B↔costAt stdCanonical r i stdCanonical.one s W):=
    fun i hi=>⟨hAe i hi,hBe i hi⟩
  rw [←selected_less_exact stdCanonical r w s W A B hEq]
  apply standard_canonical_loc_optimal L x A B
  · intro i hi
    exact (hAe i ⟨Nat.le_of_lt hi,Nat.ne_of_lt hi⟩).trans (ha i hi)
  · intro i hi
    exact (hBe i ⟨Nat.le_of_lt hi,Nat.ne_of_lt hi⟩).trans (hb i hi)

end ATG.PaperIVBalanced1085
