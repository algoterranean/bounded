import LeastSat3165
import FailedInductionGood3189
import AcceptGood3189
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "three" => num M 3
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem terminalAccept3189(F N u v T p r z:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hdouble:r=A.add p p)(hz:ltP A z p)(hsat:RawSat3165 A P F N (A.add p z))
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) p)) T):
    let n:=A.mul three N
    ∃k Z W,ltP A k p∧RawSat3165 A P F N (A.add p k)∧leP A Z T∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      Init3173 A P W n T F∧
      PrefixSteps3149 A P n T Z W F∧
      GoodPrefix3181 A P n T Z W∧
      shapeI2997 M q b n T Z W∧
      (M).bit (stateAtI M q b n T Z q) W∧
      RowFrame3021 A P q b n T (A.add p k) W Z (A.succ n) (num M 66) A.zero A.zero:=by
  dsimp only
  let n:=A.mul three N
  let init:=parserStart3085 A n
  let budget:=trialBudget3157 A P N u v
  obtain ⟨k,hk,hyes,hno⟩:=leastSat3165 A P p F N z hsat
  have hkp:=le_lt_trans A C _ _ _ hk hz
  have hlimit:leP A (A.succ k) p:=(succ_le_lt A C _ _).mpr hkp
  obtain ⟨origin,W0,ho,hw⟩:=prefixFailedInduction3189 A P F N u v T p r (A.succ k) hg hc hp hr hdouble hlimit
    (fun j hj=>hno j ((succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp hj))) hn h1 hroom k (lt_self_succ A C _)
  have hbudget:leP A (A.add origin budget) T:=le_trans A C _ _ _
    (roomAdvance3157 A P init k budget origin (A.add origin budget) ho (le_refl A C _))
    (le_trans A C _ _ _ (add_mono_left A C _ _ init (mul_mono_left A C _ _ budget hlimit)) hroom)
  have ht:=le_trans A C _ _ _ (trialAcceptBound3157 A P N u v origin) hbudget
  obtain ⟨W,hst,hrank,hinit,hprefix,hgood,hshape,hbit,hend⟩:=acceptPrefix3189 A P F N (A.add p k) u v T origin W0 hg hyes hc hw ht hn h1
  exact ⟨k,_,W,hkp,hyes,ht,hst,hrank,hinit,hprefix,hgood,hshape,hbit,hend⟩
#print axioms terminalAccept3189
end ATG.PAResearch.L2781
