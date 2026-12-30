import ShiftWhole2997
import RankRead2989
import ShiftOneHot2989
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

local notation "Q" => expanded_half A C
def controlsRankEnv2997(QB HB stride h s rank:A.α):A.Env:=
  Arithmetic.push QB (Arithmetic.push HB (Arithmetic.push stride (Arithmetic.push h (Arithmetic.push s (fun _=>rank)))))
include P in
theorem controlRankExact2997(n x B QB HB stride h s rank i off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B
      (controlsRankEnv2997 A QB HB stride h s rank)))) controlD2973↔
    ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB (A.succ i)∨
      ∃j,ltP A A.zero j∧ltP A j (num M 5)∧off=A.add HB (A.mul j stride)):=by
  unfold controlD2973
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,Arithmetic.dor_eval,
      Arithmetic.dor_eval]
  change (ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB (A.succ i)∨
      ∃j,feval E _ (dand _ _)))↔_
  have h5:num M 5=A.succ (A.succ (A.succ (A.succ (A.succ A.zero)))):=by
    change A.add (A.add (A.add (A.add (A.add A.zero (oneA A)) (oneA A)) (oneA A)) (oneA A)) (oneA A)=_
    simp only [add_one A C]
  rw [h5]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H]
  change ((ltP A A.zero j∧ltP A j (A.succ (A.succ (A.succ (A.succ (A.succ A.zero))))))∧
    off=A.add HB (A.mul j stride))↔_
  simp only [and_assoc]


include P in
theorem rankAreaI2997:
    rankSize2965 A P (num M 66) (num M 7)=num M 476:=by
  unfold rankSize2965
  rw [←numAdd2973 A P,←numMul2981 A P]

def rankHeader2997:DFormula:=bitD (.var 10) (.var 0)

include P in
theorem rankHeaderExact2997(a start n x B QB HB stride h s rank:A.α):
    feval E (Arithmetic.push a (Arithmetic.push start
      (carryParams2965 A n x B (controlsRankEnv2997 A QB HB stride h s rank)))) rankHeader2997↔(M).bit a rank:=by
  unfold rankHeader2997
  rw [bitD_internal E H Q]
  rfl

include P in
theorem controlRankIrrelevant2997(n x B QB HB stride h s rank i off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B
      (controlsRankEnv2997 A QB HB stride h s rank)))) controlD2973 ↔
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B
      (controlsEnv2973 A QB HB stride h s)))) controlD2973:=by
  rw [controlRankExact2997 A P,controlExact2973 A P]

-- Single physically shifted packed W with actual rank header, both-
-- polarity control slots, all tape0 cells and all four other tapes blank.
include P in
theorem completeShiftGrid2997(n T x h s start:A.α)(hn:leP A n T):
    let q:=num M 66
    let b:=num M 7
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then embedWord2973 A nativeWord else W) (staticFormula .decision)∧
      (∀i,leP A (A.add start i) T→linkedTape2957 A P q b n T (A.add start i) x i W)∧
      (∀i off,leP A (A.add start i) T→ltP A off (cellBase2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start i) off) W↔
          feval E (Arithmetic.push off (Arithmetic.push i
            (carryParams2965 A n x (cellBase2965 A P q n T)
              (controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s)))) controlD2973))∧
      (∀i j p,leP A (A.add start i) T→ltP A A.zero j→ltP A j (num M 5)→leP A p T→
        pairAtI M W (cellAtI M q b n T (A.add start i) j p) A.zero):=by
  dsimp only
  let q:=num M 66
  let b:=num M 7
  let rank:=embedWord2973 A nativeRankMarked2981
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let B:=cellBase2965 A P q n T
  let ρ:=controlsRankEnv2997 A QB HB (A.succ T) h s rank
  have hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
    (carryParams2965 A n x B ρ))) controlD2973→ltP A off B:=by
    intro i off hf
    exact ((controlRankExact2997 A P _ _ _ _ _ _ _ _ _ _ _).mp hf).1
  obtain ⟨W,hlen,hh,hr⟩:=shiftedGrid2989 A P (dor controlD2973 tapeLocalD2965) rankHeader2997
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) start (carryParams2965 A n x B ρ)
  have hW:shiftedWholeRule2997 A P q b n T x W start controlD2973 ρ:=
    fun i off hi hoff=>hr i off ((lt_succ_le A C _ _).mpr hi) hoff
  have hR:rankSize2965 A P q b=num M 476:=rankAreaI2997 A P
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hR]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) (rankSize2965 A P q b):=by
      rw [hR]
      rw [show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    rw [hh _ hj',rankHeaderExact2997 A P]
    exact embedWordBit2973 A P _ _
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,?_,?_,?_⟩
  · exact fun i hi=>shiftedRuleLinked2997 A P q b n T x W start i controlD2973 ρ hi hg hW
  · intro i off hi hoff
    exact (shiftedRuleControl2997 A P q b n T x W start i off controlD2973 ρ hi hoff hW).trans
      (controlRankIrrelevant2997 A P _ _ _ _ _ _ _ _ _ _ _)
  · exact fun i j p hi hj0 hj5 hp=>shiftedOtherBlank2997 A P q b n T x W start i j p controlD2973 ρ hn hi hj0 hj5 hp hg hW

#print axioms controlRankExact2997
#print axioms rankAreaI2997
#print axioms rankHeaderExact2997
#print axioms controlRankIrrelevant2997
#print axioms completeShiftGrid2997
end ATG.PAResearch.L2781
