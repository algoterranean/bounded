import CarryPivot3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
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

-- Stationary input, forward cursor, entire physical tape echoed.
-- [k,L,q,b,n,T,start,origin,W,ip,h].
def rightEnv3506(A:Arithmetic.{0})(L q b n T start origin W ip h:A.α):A.Env:=
 fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
 if j=4 then T else if j=5 then start else if j=6 then origin else if j=7 then W else if j=8 then ip else h
def rightOldT3506:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.var 8) (.var 0)
def rightNewT3506:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def rightEqD3506:DFormula:=dand
 (iffD3402 (bitD (.var 9) rightOldT3506) (bitD (.var 9) rightNewT3506))
 (iffD3402 (bitD (.var 9) (.add rightOldT3506 (nTerm3101 1)))
  (bitD (.var 9) (.add rightNewT3506 (nTerm3101 1))))
def rightTapeD3506:DFormula:=.all (.imp (dle (.var 0) (.var 6)) rightEqD3506)
def rightCoreD3506:DFormula:=dand
 (bitD (.var 8) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (nTerm3101 27)))
 (dand (bitD (.var 8) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 9)))
  (dand (bitD (.var 8) (candHeadT3402 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.add (.var 10) (.var 0))))
   rightTapeD3506))
def rightD3506:DFormula:=.imp (dle (.var 0) (.var 1)) rightCoreD3506

theorem rightExact3506(k L q b n T start origin W ip h:A.α):
 feval E (Arithmetic.push k (rightEnv3506 A L q b n T start origin W ip h)) rightD3506↔
 (leP A k L→EchoFrame3426 A P q b n T origin (A.add start k) W (num M 27) ip (A.add h k)):=by
 unfold rightD3506
 change (feval E _ (dle _ _)→feval E _ rightCoreD3506)↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold rightCoreD3506 EchoFrame3426
 rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,nTermEval3101 A P];apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P];apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P];apply and_congr Iff.rfl
 unfold rightTapeD3506
 change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (rightEnv3506 A L q b n T start origin W ip h))) (dle _ _)→
  feval E _ rightEqD3506)↔_
 apply forall_congr';intro p
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold rightEqD3506
 rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
 simp only [bitD_internal E H Q,rightOldT3506,rightNewT3506,candCellTExact3402 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms rightExact3506
end ATG.PAResearch.L3506
