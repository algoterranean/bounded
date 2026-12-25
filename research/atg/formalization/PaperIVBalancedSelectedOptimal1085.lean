import PaperIVBalancedCostProjection1085
import PaperIVBalancedCompareFinite1085
import StandardV0

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIModEntail
open PaperIVBalanced1080 PaperIVBalanced1083 PaperIVBalanced1084
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
set_option maxHeartbeats 2000000

/-- Native semantic strict improvement of the selected actual output
wires; no arbitrary projected string is part of this statement. -/
def SelectedLess (M : Model) (r w : M.Num) (s : SEnv M) (W : M.Str) : Prop :=
  ∃ j,strict M j w ∧ ¬costAt M r j (nv M 2) s W ∧ costAt M r j M.one s W ∧
    ∀ k,strict M k w→strict M j k→(costAt M r k (nv M 2) s W↔costAt M r k M.one s W)

theorem selected_less_exact (M : Model) (r w : M.Num) (s : SEnv M) (W A B : M.Str)
    (h:∀ i,strict M i w→(M.bit i A↔costAt M r i (nv M 2) s W) ∧
      (M.bit i B↔costAt M r i M.one s W)) :
    LexLess M A B w↔SelectedLess M r w s W := by
  constructor
  · rintro ⟨j,hj,ha,hb,hEq⟩
    refine ⟨j,hj,fun hh=>ha ((h j hj).1.mpr hh),(h j hj).2.mp hb,?_⟩
    intro k hk hjk
    exact ((h k hk).1.symm.trans (hEq k hk hjk)).trans (h k hk).2
  · rintro ⟨j,hj,ha,hb,hEq⟩
    refine ⟨j,hj,fun hh=>ha ((h j hj).1.mp hh),(h j hj).2.mpr hb,?_⟩
    intro k hk hjk
    exact ((h k hk).1.trans (hEq k hk hjk)).trans (h k hk).2.symm

/-- Standard canonical finite-set model may trim trailing zero cost bits.
Their numerical costs and ordinary LOC optimum still agree through the
represented width, not through an assumption of equal string lengths. -/
theorem standard_canonical_loc_optimal {n k l w : Nat} (L : LOC n k l w) (x : Fin n→Bool)
    (A B : stdCanonical.Str)
    (ha:∀ i< w, stdCanonical.bit i A↔(L.cost (L.next x)).getD i false=true)
    (hb:∀ i< w, stdCanonical.bit i B↔(L.cost x).getD i false=true) :
    ¬LexLess stdCanonical A B w↔L.optimal x := by
  rw [←loc_lexical_optimal]
  apply not_congr
  constructor
  · rintro ⟨j,hj,hA,hB,hEq⟩
    have hj':Nat.lt j w:=by change Nat.le j w ∧ j≠w at hj;exact Nat.lt_of_le_of_ne hj.1 hj.2
    refine ⟨j,hj,?_ ,?_ ,?_⟩
    · exact fun h=>hA ((ha j hj').mpr h)
    · exact (hb j hj').mp hB
    · intro k hk hjk
      have hk':Nat.lt k w:=by change Nat.le k w ∧ k≠w at hk;exact Nat.lt_of_le_of_ne hk.1 hk.2
      exact ((ha k hk').symm.trans (hEq k hk hjk)).trans (hb k hk')
  · rintro ⟨j,hj,hA,hB,hEq⟩
    have hj':Nat.lt j w:=by change Nat.le j w ∧ j≠w at hj;exact Nat.lt_of_le_of_ne hj.1 hj.2
    refine ⟨j,hj,?_ ,?_ ,?_⟩
    · exact fun h=>hA ((ha j hj').mp h)
    · exact (hb j hj').mpr hB
    · intro k hk hjk
      have hk':Nat.lt k w:=by change Nat.le k w ∧ k≠w at hk;exact Nat.lt_of_le_of_ne hk.1 hk.2
      exact ((ha k hk').trans (hEq k hk hjk)).trans (hb k hk').symm

end ATG.PaperIVBalanced1085
