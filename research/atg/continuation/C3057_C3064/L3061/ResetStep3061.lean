import ResetMeta3061
import TokenData3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- At any positive bounded physical input head the scanned symbol is
-- a numeral 1,2 or3, never the left-origin sentinel 0.
include P in
theorem resetInput3061(n j F:A.α)(hj:leP A j n):
    ∃a:Nat,0<a∧a<4∧inputSymbolI M n (A.succ j) (num M a) F:=by
  rcases (le_lt_or_eq A C _ _).mp hj with hlt|rfl
  · by_cases hb:(M).bit j F
    · exact ⟨2,by decide,by decide,dataSymbol3037 A P F n j 1 hlt (Or.inr ⟨rfl,hb⟩)⟩
    · exact ⟨1,by decide,by decide,dataSymbol3037 A P F n j 0 hlt (Or.inl ⟨rfl,hb⟩)⟩
  · exact ⟨3,by decide,by decide,Or.inr (Or.inl ⟨(scEq3005 A P j).symm,rfl⟩)⟩

-- State3 (physical input reset), one left move; work origin blank,
-- all actual assignment bits unchanged.
include P in
theorem resetLeft3061(n T x row j W F:A.α)(hn:leP A n T)(hj:leP A j n)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ j) (num M 3) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) j (num M 3) A.zero A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  obtain ⟨a,ha0,ha,hread⟩:=resetInput3061 A P n j F hj
  obtain ⟨dst,acts⟩:=resetLeftMeta3061 a ha0 ha
  have hh:leP A (A.succ j) (A.succ n):=by
    obtain ⟨u,hu⟩:=hj;exact ⟨u,by rw [succ_add A C,hu]⟩
  have hhn:leP A j (A.succ n):=le_trans A C _ _ _ hj (lt_le A _ _ (lt_self_succ A C _))
  refine frameStableLive3037 A P n T x (A.succ j) j row A.zero A.zero A.zero W F 3 a 0
    (by decide) ha (by decide) hn hh hhn hread (zero_le A C _) (zero_le A C _) hrank f0 ?_
    (rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row _ _ _ _ f0)) ?_ ?_ ?_
  · rw [dst];exact f1
  · rw [acts];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P j).symm⟩
  · rw [acts];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · rw [acts];rfl

-- At input origin state3 moves input right to first data position and
-- enters the historical token parser base mode 0 (state10).
include P in
theorem resetExit3061(n T x row W F:A.α)(hn:leP A n T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:RowFrame3021 A P q b n T x W row A.zero (num M 3) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (oneA A) (num M (base 0)) A.zero A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hN:leP A (oneA A) (A.succ n):=(succ_le_lt A C _ _).mpr (succ_pos A C _)
  refine frameStableLive3037 A P n T x A.zero (oneA A) row A.zero A.zero A.zero W F 3 0 0
    (by decide) (by decide) (by decide) hn (zero_le A C _) hN (Or.inl ⟨rfl,rfl⟩)
    (zero_le A C _) (zero_le A C _) hrank f0 ?_
    (rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row _ _ _ _ f0)) ?_ ?_ ?_
  · rw [resetOriginMeta3061.1];exact f1
  · rw [resetOriginMeta3061.2]
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨⟨zero_le A C _,fun he=>(C).noZero _ ((scEq3005 A P n).symm ▸ he.symm)⟩,
      (scEq3005 A P A.zero).symm⟩⟩)
  · rw [resetOriginMeta3061.2];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · rw [resetOriginMeta3061.2];rfl

#print axioms resetInput3061
#print axioms resetLeft3061
#print axioms resetExit3061
end ATG.PAResearch.L2781
