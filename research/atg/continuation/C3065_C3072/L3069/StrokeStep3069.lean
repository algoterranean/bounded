import TokenRead3037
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

-- A single actual unary stroke 100 preserves assignment and advances
-- first work head, with exact native literal-mode state returning.
include P in
theorem oneStroke3069(n T x row j p W F:A.α)(m:Nat)(hm:4≤m)(hm8:m<8)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)(hp:leP A (A.succ p) T)
    (hb0:(M).bit j F)(hb1:¬(M).bit (A.succ j) F)(hb2:¬(M).bit (A.succ (A.succ j)) F)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (fr0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base m)) p A.zero)
    (fr1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first m 1)) p A.zero)
    (fr2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second m 2)) p A.zero)
    (fr3:RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) (A.succ (A.succ (A.succ (A.succ j))))
      (num M (base m)) (A.succ p) A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hp0:leP A p T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  obtain ⟨w0,hw0,hpair⟩:=tapeZeroValid2997 A P q b n T x W row A.zero p hp0
    (frameTape3021 A P q b n T x W row _ _ _ _ fr0)
  obtain ⟨w,hw,he⟩:=finiteIndex2973 A P w0 2 hw0
  rw [he] at hpair
  have ht:tokenFinish m (2*(2*1+0)+0) w=⟨base m,2,w,2⟩:=by
    unfold tokenFinish
    simp [show ¬m<2 by omega,show ¬m<4 by omega]
  have hhn:leP A (A.succ (A.succ (A.succ (A.succ j)))) (A.succ n):=by
    have hx:leP A (A.succ (A.succ (A.succ j))) n:=(succ_le_lt A C _ _).mpr hj
    obtain ⟨u,hu⟩:=hx;exact ⟨u,by rw [succ_add A C,hu]⟩
  refine tokenRead3037 A P n T x row j p (A.succ p) (A.succ (A.succ (A.succ (A.succ j)))) A.zero W F
    m 1 0 0 w hm8 (by decide) (by decide) (by decide) (by omega) hn hj hp0 hp hhn
    (Or.inr ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inl ⟨rfl,hb2⟩) hrank fr0 fr1 fr2 ?_ hpair ?_ ?_
  · rw [ht];exact fr3
  · rw [ht];exact dataRight3037 A P n _ hj
  · rw [ht];exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P p).symm⟩)

#print axioms oneStroke3069
end ATG.PAResearch.L2781
