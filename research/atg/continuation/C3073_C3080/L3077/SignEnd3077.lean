import TokenGrid3077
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

def clauseMode3077(sat:Bool):Nat:=if sat then 3 else 2
def literalMode3077(sat positive:Bool):Nat:=2*clauseMode3077 sat+(if positive then 0 else 1)
def signBit3077(positive:Bool):Nat:=if positive then 0 else 1
def digit3077(v:Bool):Nat:=if v then 2 else 1
def rewindMode3077(v:Bool):Nat:=if v then 8 else 7

theorem signMeta3077(sat pos:Bool):
    tokenFinish (clauseMode3077 sat) (2+signBit3077 pos) 0=⟨base (literalMode3077 sat pos),2,0,1⟩:=by
  cases sat <;> cases pos <;> rfl
theorem endMeta3077(sat pos val:Bool):
    tokenFinish (literalMode3077 sat pos) 5 (digit3077 val)=⟨rewindMode3077 (sat || (val==pos)),2,digit3077 val,0⟩:=by
  cases sat <;> cases pos <;> cases val <;> rfl

include P in
theorem headThree3077(j n:A.α)(hj:ltP A (A.succ (A.succ j)) n):
    leP A (A.succ (A.succ (A.succ (A.succ j)))) (A.succ n):=by
  obtain ⟨u,hu⟩:=(succ_le_lt A C _ _).mpr hj
  exact ⟨u,by rw [succ_add A C,hu]⟩

include P in
theorem signToken3077(n T x row j F:A.α)(sat pos:Bool)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)
    (hfinal:leP A (sc M (sc M (sc M row))) T)
    (hb0:¬(M).bit j F)(hb1:(M).bit (A.succ j) F)
    (hb2:dataBit3037 A P F (A.succ (A.succ j)) (signBit3077 pos)):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
       Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
       Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
       RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) (A.succ (A.succ (A.succ (A.succ j))))
         (num M (base (literalMode3077 sat pos))) A.zero A.zero:=by
  let m:=clauseMode3077 sat
  let hnext:=A.succ (A.succ (A.succ (A.succ j)))
  obtain ⟨W,hrank,hstat,f0,f1,f2,f3⟩:=fourFrames3077 A P n T x row j A.zero hnext A.zero
    (base m) (first m 0) (second m 1) (base (literalMode3077 sat pos)) hfinal
  refine ⟨W,hstat,?_,f3⟩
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
theorem exactDigit3077(n T x row j W:A.α)(val:Bool)(hj:ltP A j n)(hp:leP A (A.succ j) T)
    (hv:((M).bit j x↔val=true))(ht:linkedTape2957 A P q b n T row x A.zero W):
    pairAtI M W (cellAtI M q b n T row A.zero (A.succ j)) (num M (digit3077 val)):=by
  obtain ⟨hl,hh⟩:=ht _ hp
  cases val
  · have hb:¬(M).bit j x:=fun h=>Bool.noConfusion (hv.mp h)
    exact Or.inr (Or.inl ⟨zero_add A C _,
      fun hp=>hb ((tapeAtTrue2949 A P _ _ _ _ hj).mp (hl.mp hp)).2,
      hh.mpr ((tapeAtFalse2949 A P _ _ _ _ hj).mpr (fun hp=>hb hp.2))⟩)
  · have hb:(M).bit j x:=hv.mpr rfl
    exact Or.inr (Or.inr ⟨rfl,hl.mpr ((tapeAtTrue2949 A P _ _ _ _ hj).mpr ⟨zero_le A C _,hb⟩),
      fun hp=>((tapeAtFalse2949 A P _ _ _ _ hj).mp (hh.mp hp)) ⟨zero_le A C _,hb⟩⟩)

include P in
theorem endToken3077(n T x row j a F:A.α)(sat pos val:Bool)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)(ha:ltP A a n)
    (hfinal:leP A (sc M (sc M (sc M row))) T)
    (hb0:(M).bit j F)(hb1:¬(M).bit (A.succ j) F)(hb2:(M).bit (A.succ (A.succ j)) F)
    (hv:((M).bit a x↔val=true)):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
       Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
       Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
       RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) (A.succ (A.succ (A.succ (A.succ j))))
         (num M (rewindMode3077 (sat || (val==pos)))) a A.zero:=by
  let m:=literalMode3077 sat pos
  let hnext:=A.succ (A.succ (A.succ (A.succ j)))
  obtain ⟨W,hrank,hstat,f0,f1,f2,f3⟩:=fourFrames3077 A P n T x row j (A.succ a) hnext a
    (base m) (first m 1) (second m 2) (rewindMode3077 (sat || (val==pos))) hfinal
  have hp:leP A (A.succ a) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ha) hn
  have hp0:leP A a T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  have hr:=exactDigit3077 A P n T x row a W val ha hp hv (frameTape3021 A P q b n T x W row _ _ _ _ f0)
  refine ⟨W,hstat,?_,f3⟩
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

#print axioms signMeta3077
#print axioms endMeta3077
#print axioms signToken3077
#print axioms exactDigit3077
#print axioms endToken3077
end ATG.PAResearch.L2781
