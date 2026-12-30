import SignEnd3077
import TokenRead3037
import StableTape3029
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem signFramesStep3077(n T x row j W F:A.α)(sat pos:Bool)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)
    (hb0:¬(M).bit j F)(hb1:(M).bit (A.succ j) F)
    (hb2:dataBit3037 A P F (A.succ (A.succ j)) (signBit3077 pos))
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base (clauseMode3077 sat))) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first (clauseMode3077 sat) 0)) A.zero A.zero)
    (f2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second (clauseMode3077 sat) 1)) A.zero A.zero)
    (f3:RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) (A.succ (A.succ (A.succ (A.succ j)))) (num M (base (literalMode3077 sat pos))) A.zero A.zero):
      Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  let m:=clauseMode3077 sat
  let hnext:=A.succ (A.succ (A.succ (A.succ j)))
  have hr:=rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  refine tokenRead3037 A P n T x row j A.zero A.zero hnext A.zero W F m 0 1 (signBit3077 pos) 0
    (by cases sat <;> decide) (by decide) (by decide) (by cases pos <;> decide) (by decide)
    hn hj (zero_le A C _) (zero_le A C _) (headThree3077 A P j n hj)
    (Or.inl ⟨rfl,hb0⟩) (Or.inr ⟨rfl,hb1⟩) hb2 hrank f0 f1 f2 ?_ hr ?_ ?_
  · rw [show 2*(2*0+1)+signBit3077 pos=2+signBit3077 pos from rfl,signMeta3077]
    exact f3
  · rw [show 2*(2*0+1)+signBit3077 pos=2+signBit3077 pos from rfl,signMeta3077]
    exact dataRight3037 A P n _ hj
  · rw [show 2*(2*0+1)+signBit3077 pos=2+signBit3077 pos from rfl,signMeta3077]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

include P in
theorem endFramesStep3077(n T x row j a W F:A.α)(sat pos val:Bool)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)(ha:ltP A a n)
    (hb0:(M).bit j F)(hb1:¬(M).bit (A.succ j) F)(hb2:(M).bit (A.succ (A.succ j)) F)
    (hv:((M).bit a x↔val=true))
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base (literalMode3077 sat pos))) (A.succ a) A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first (literalMode3077 sat pos) 1)) (A.succ a) A.zero)
    (f2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second (literalMode3077 sat pos) 2)) (A.succ a) A.zero)
    (f3:RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) (A.succ (A.succ (A.succ (A.succ j)))) (num M (rewindMode3077 (sat || (val==pos)))) a A.zero):
      Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  let m:=literalMode3077 sat pos
  let hnext:=A.succ (A.succ (A.succ (A.succ j)))
  have hp:leP A (A.succ a) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ha) hn
  have hp0:leP A a T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  have hr:=exactDigit3077 A P n T x row a W val ha hp hv (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  refine tokenRead3037 A P n T x row j (A.succ a) a hnext A.zero W F m 1 0 1 (digit3077 val)
    (by cases sat <;> cases pos <;> decide) (by decide) (by decide) (by decide) (by cases val <;> decide)
    hn hj hp hp0 (headThree3077 A P j n hj)
    (Or.inr ⟨rfl,hb0⟩) (Or.inl ⟨rfl,hb1⟩) (Or.inr ⟨rfl,hb2⟩) hrank f0 f1 f2 ?_ hr ?_ ?_
  · rw [show 2*(2*1+0)+1=5 from rfl,endMeta3077]
    exact f3
  · rw [show 2*(2*1+0)+1=5 from rfl,endMeta3077]
    exact dataRight3037 A P n _ hj
  · rw [show 2*(2*1+0)+1=5 from rfl,endMeta3077]
    exact Or.inl ⟨rfl,Or.inr (scEq3005 A P a).symm⟩

#print axioms signFramesStep3077
#print axioms endFramesStep3077
end ATG.PAResearch.L2781
