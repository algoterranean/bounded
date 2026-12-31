import VerifyLeft3426
import CandidateSyntax3402
import MeasureSyntax3386
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- After binding both remaining h and compared p:
-- [p,h,k,len,q,b,n,T,start,origin,W,state,ip].
def rewOldT3434:PATerm:=candCellT3402 (.var 4) (.var 5) (.var 6) (.var 7) (.var 9) (.var 0)
def rewNewT3434:PATerm:=candCellT3402 (.var 4) (.var 5) (.var 6) (.var 7) (.add (.var 8) (.var 2)) (.var 0)
def rewEqD3434:DFormula:=dand
    (iffD3402 (bitD (.var 10) rewOldT3434) (bitD (.var 10) rewNewT3434))
    (iffD3402 (bitD (.var 10) (.add rewOldT3434 (nTerm3101 1)))
       (bitD (.var 10) (.add rewNewT3434 (nTerm3101 1))))
def rewTapeD3434:DFormula:=.all (.imp (dle (.var 0) (.var 7)) rewEqD3434)

-- With binding h:
-- [h,k,len,q,b,n,T,start,origin,W,state,ip].
def rewFrameD3434:DFormula:=dand
    (bitD (.var 9) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 10)))
    (dand (bitD (.var 9) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 11)))
      (dand (bitD (.var 9) (candHeadT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)))
        rewTapeD3434))
def rewBodyD3434:DFormula:=dand (.eq (.add (.var 1) (.var 0)) (.var 2)) rewFrameD3434
def rewD3434:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex rewBodyD3434)
def rewEnv3434(A:Arithmetic.{0})(len q b n T start origin W state ip:A.α):A.Env:=
  fun j=>if j=0 then len else if j=1 then q else if j=2 then b else if j=3 then n else
    if j=4 then T else if j=5 then start else if j=6 then origin else if j=7 then W else if j=8 then state else ip
def RewCore3434(k len q b n T start origin W state ip:A.α):Prop:=
  ∃h,A.add k h=len∧EchoFrame3426 A P q b n T origin (A.add start k) W state ip h

theorem rewExact3434(k len q b n T start origin W state ip:A.α):
    feval E (Arithmetic.push k (rewEnv3434 A len q b n T start origin W state ip)) rewD3434↔
    (leP A k len→RewCore3434 A P k len q b n T start origin W state ip):=by
  unfold rewD3434
  change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (rewEnv3434 A len q b n T start origin W state ip))) rewBodyD3434)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold RewCore3434
  apply exists_congr;intro h
  unfold rewBodyD3434
  rw [Arithmetic.dand_eval]
  apply and_congr Iff.rfl
  unfold rewFrameD3434 EchoFrame3426
  rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P]
  apply and_congr Iff.rfl
  unfold rewTapeD3434
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push h (Arithmetic.push k (rewEnv3434 A len q b n T start origin W state ip)))) (dle _ _)→
      feval E _ rewEqD3434)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold rewEqD3434
  rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
  simp only [bitD_internal E H Q,rewOldT3434,rewNewT3434,candCellTExact3402 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
#print axioms rewExact3434
end ATG.PAResearch.L3434
