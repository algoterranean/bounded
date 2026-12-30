import FrameGrammar3157
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "rankW" => embedWord2973 A nativeRankMarked2981

-- Free [origin,n,T,code,W,F] as exact old prefix evaluator.
def staticNum3157:TS
  | 0=>nTerm3101 66
  | _=>nTerm3101 7
def staticStr3157:TS
  | 0=>.var 3
  | _=>.var 4
def staticD3157:DFormula:=trueChecker3157 (staticFormula .decision) staticNum3157 staticStr3157
include P in
theorem staticExact3157(origin n T code W F:A.α):
    feval E (stepEnv3157 A origin n T code W F) staticD3157↔
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then code else W) (staticFormula .decision):=by
  unfold staticD3157
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (stepEnv3157 A origin n T code W F) staticNum3157=(fun i=>num M (nativeStaticNums2981 i)):=by
    funext i;cases i
    · exact nTermEval3101 A P _ 66
    · exact nTermEval3101 A P _ 7
  have hs:Arithmetic.envT E (stepEnv3157 A origin n T code W F) staticStr3157=(fun j=>if j=0 then code else W):=by
    funext i;cases i <;> rfl
  rw [hn,hs]

-- Free [rank,W], quantify all protected rank-header bits, exact fixed
-- code rank word as a represented arithmetic parameter.
def rankAgreeD3157:DFormula:=
  .all (.imp (dlt (.var 0) (nTerm3101 476))
    (iff3101 (bitD (.var 1) (.var 0)) (bitD (.var 2) (.var 0))))
include P in
theorem rankAgreeExact3157(W rank:A.α):
    feval E (Arithmetic.push rank (fun _=>W)) rankAgreeD3157↔
    RankAgree3149 A P rank W:=by
  unfold rankAgreeD3157 RankAgree3149
  change (∀k,feval E (Arithmetic.push k (Arithmetic.push rank (fun _=>W))) (dlt _ _)→
    feval E (Arithmetic.push k (Arithmetic.push rank (fun _=>W))) (iff3101 _ _))↔_
  apply forall_congr';intro k
  rw [Arithmetic.dlt_eval E H,nTermEval3101 A P,←rankAreaI2997 A P]
  apply imp_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

-- The actual ready-at-assignment invariant; no global candidate
-- schedule retained in its syntax. A fresh candidate parser is
-- safely attached at the matching full entry row before each trial.
-- Free [x,origin,W,n,T,F,code,rank].
def readyStepMap3157:TS
  | 0=>.var 1
  | 1=>.var 3
  | 2=>.var 4
  | 3=>.var 6
  | 4=>.var 2
  | _=>.var 5
def readyRankMap3157:TS
  | 0=>.var 7
  | _=>.var 2
def readyRowMap3157:TS
  | 0=>.var 3
  | 1=>.var 4
  | 2=>.var 0
  | 3=>.var 2
  | 4=>.var 1
  | 5=>.succ .zero
  | 6=>nTerm3101 10
  | _=>.zero
def readyD3157:DFormula:=
  dand (substF readyStepMap3157 staticD3157)
    (dand (substF readyRankMap3157 rankAgreeD3157)
      (dand (substF readyStepMap3157 prefixStepsD3157) (substF readyRowMap3157 rowFrameD3157)))
def readyEnv3157(x origin W n T F code rank:A.α):A.Env:=
  Arithmetic.push x (Arithmetic.push origin (Arithmetic.push W (Arithmetic.push n (Arithmetic.push T
    (Arithmetic.push F (Arithmetic.push code (fun _=>rank)))))))
def Ready3157(x origin W n T F:A.α):Prop:=
  Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
  (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
  PrefixSteps3149 A P n T origin W F∧
  RowFrame3021 A P q b n T x W origin (oneA A) (num M (base 0)) A.zero A.zero

include P in
theorem readyExact3157(x origin W n T F:A.α):
    feval E (readyEnv3157 A x origin W n T F codeW rankW) readyD3157↔Ready3157 A P x origin W n T F:=by
  unfold readyD3157 Ready3157
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
  have hs:Arithmetic.envT E (readyEnv3157 A x origin W n T F codeW rankW) readyStepMap3157=stepEnv3157 A origin n T codeW W F:=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  have hr:Arithmetic.envT E (readyEnv3157 A x origin W n T F codeW rankW) readyRankMap3157=Arithmetic.push rankW (fun _=>W):=by
    funext i;cases i <;> rfl
  have hf:Arithmetic.envT E (readyEnv3157 A x origin W n T F codeW rankW) readyRowMap3157=rowEnv3157 A n T x W origin (oneA A) (num M (base 0)) A.zero A.zero:=by
    funext i;rcases i with _|_|_|_|_|_|_|_|i
    all_goals first | rfl | exact nTermEval3101 A P _ 10
  rw [hs,hr,hf]
  refine and_congr (staticExact3157 A P origin n T codeW W F) (and_congr ?_ (and_congr (prefixStepsExact3157 A P origin n T codeW W F) (rowFrameExact3157 A P n T x W origin (oneA A) (num M (base 0)) A.zero A.zero)))
  refine (rankAgreeExact3157 A P W rankW).trans ?_
  constructor
  · intro h j hj
    have hk:ltP A (num M j) (rankSize2965 A P q b):=by
      rw [rankAreaI2997 A P,numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    exact (h _ hk).symm.trans (embedWordBit2973 A P _ _)
  · intro h
    exact rankAgreeFixed3149 A P rankW W (fun _ _=>embedWordBit2973 A P _ _) h

#print axioms staticExact3157
#print axioms rankAgreeExact3157
#print axioms readyExact3157
end ATG.PAResearch.L2781
