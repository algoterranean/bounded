import LiteralRun3077
import ParserEnd3061
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "s3" => fun z=>sc M (sc M (sc M z))

theorem openMeta3085(m:Nat)(hm:m<2):tokenFinish m 0 0=⟨base 2,2,0,1⟩:=by
  unfold tokenFinish
  simp [hm]
theorem closeMeta3085(sat:Bool):
    tokenFinish (clauseMode3077 sat) 1 0=(if sat then ⟨base 1,2,0,1⟩ else ⟨6,1,0,2⟩):=by
  cases sat <;> rfl

include P in
theorem openClauseFrames3085(n T x row j W F:A.α)(m:Nat)(hm:m<2)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)
    (hb0:¬(M).bit j F)(hb1:¬(M).bit (A.succ j) F)(hb2:¬(M).bit (A.succ (A.succ j)) F)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base m)) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first m 0)) A.zero A.zero)
    (f2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second m 0)) A.zero A.zero)
    (f3:RowFrame3021 A P q b n T x W (s3 row) (A.succ (s3 j)) (num M (base 2)) A.zero A.zero):
    ThreeSteps3077 A P n T row W F:=by
  have hr:=rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  have hf3:RowFrame3021 A P q b n T x W (s3 row) (A.succ (A.succ (A.succ (A.succ j)))) (num M (base 2)) A.zero A.zero:=by
    simpa only [scEq3005 A P] using f3
  refine tokenRead3037 A P n T x row j A.zero A.zero _ A.zero W F m 0 0 0 0 (by omega) (by decide) (by decide) (by decide) (by decide)
    hn hj (zero_le A C _) (zero_le A C _) (headThree3077 A P j n hj)
    (Or.inl ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inl ⟨rfl,hb2⟩) hrank f0 f1 f2 ?_ hr ?_ ?_
  · rw [show 2*(2*0+0)+0=0 from rfl,openMeta3085 m hm];exact hf3
  · rw [show 2*(2*0+0)+0=0 from rfl,openMeta3085 m hm];exact dataRight3037 A P n _ hj
  · rw [show 2*(2*0+0)+0=0 from rfl,openMeta3085 m hm];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

include P in
theorem closeClauseFrames3085(n T x row j W F:A.α)(sat:Bool)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)
    (ht:leP A (oneA A) T)
    (hb0:¬(M).bit j F)(hb1:¬(M).bit (A.succ j) F)(hb2:(M).bit (A.succ (A.succ j)) F)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base (clauseMode3077 sat))) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first (clauseMode3077 sat) 0)) A.zero A.zero)
    (f2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second (clauseMode3077 sat) 0)) A.zero A.zero)
    (f3:RowFrame3021 A P q b n T x W (s3 row)
      (if sat then A.succ (s3 j) else s3 j) (num M (if sat then base 1 else 6)) (if sat then A.zero else oneA A) A.zero):
    ThreeSteps3077 A P n T row W F:=by
  have hr:=rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  have hj3:leP A (A.succ (A.succ (A.succ j))) (A.succ n):=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hj) (lt_le A _ _ (lt_self_succ A C _))
  cases sat
  · have hf3:RowFrame3021 A P q b n T x W (s3 row) (A.succ (A.succ (A.succ j))) (num M 6) (oneA A) A.zero:=by
      simpa only [scEq3005 A P] using f3
    refine tokenRead3037 A P n T x row j A.zero (oneA A) _ A.zero W F 2 0 0 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) hn hj (zero_le A C _) ht hj3
      (Or.inl ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inr ⟨rfl,hb2⟩) hrank f0 f1 f2 hf3 hr ?_ ?_
    · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)
  · have hf3:RowFrame3021 A P q b n T x W (s3 row) (A.succ (A.succ (A.succ (A.succ j)))) (num M (base 1)) A.zero A.zero:=by
      simpa only [scEq3005 A P] using f3
    refine tokenRead3037 A P n T x row j A.zero A.zero _ A.zero W F 3 0 0 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) hn hj (zero_le A C _) (zero_le A C _) (headThree3077 A P j n hj)
      (Or.inl ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inr ⟨rfl,hb2⟩) hrank f0 f1 f2 hf3 hr ?_ ?_
    · exact dataRight3037 A P n _ hj
    · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

#print axioms openMeta3085
#print axioms closeMeta3085
#print axioms openClauseFrames3085
#print axioms closeClauseFrames3085
end ATG.PAResearch.L2781
