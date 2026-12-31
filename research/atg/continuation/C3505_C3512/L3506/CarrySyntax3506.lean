import CarryStep3506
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

def markerD3506(w a:PATerm):DFormula:=
 dand (bitD w a) (.neg (bitD w (.succ a)))

include P in
theorem markerExact3506(ρ:A.Env)(w a:PATerm):
 feval E ρ (markerD3506 w a)↔pairAtI M (teval E ρ w) (teval E ρ a) (num M 2):=by
 have h20:num M 2≠num M 0:=fun h=>(by decide : (2:Nat)≠0) ((numEq3370 A P 2 0).mp h)
 have h21:num M 2≠num M 1:=fun h=>(by decide : (2:Nat)≠1) ((numEq3370 A P 2 1).mp h)
 unfold markerD3506 pairAtI
 rw [Arithmetic.dand_eval,bitD_internal E H Q]
 -- Negation is reduced without unfolding bitD itself.
 change ((M).bit (teval E ρ a) (teval E ρ w)∧¬feval E ρ (bitD w (.succ a)))↔_
 rw [bitD_internal E H Q]
 simp only [Arithmetic.teval,scEq3005 A P,h20,h21,oneNum3370 A P,show (M).zero=num M 0 from rfl,false_and,false_or,true_and]
 rfl

-- free variables [k,limit,width,q,b,n,T,start,W,x,ip].
def carryEnv3506(A:Arithmetic.{0})(limit width q b n T start W x ip:A.α):A.Env:=
 fun j=>if j=0 then limit else if j=1 then width else if j=2 then q else if j=3 then b else
 if j=4 then n else if j=5 then T else if j=6 then start else if j=7 then W else if j=8 then x else ip

def carryCellT3506(p:PATerm):PATerm:=
 candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 0)) p

-- Under payload binder [p,k,limit,width,q,b,n,T,start,W,x,ip].
def carryPayloadT3506:PATerm:=
 candCellT3402 (.var 4) (.var 5) (.var 6) (.var 7) (.add (.var 8) (.var 1)) (.succ (.var 0))

def carryPayloadD3506:DFormula:=
 .all (.imp (dlt (.var 0) (.var 3))
  (dand (.neg (bitD (.var 9) carryPayloadT3506))
    (iffD3402 (bitD (.var 9) (.succ carryPayloadT3506))
      (dand (.neg (dlt (.var 0) (.var 1))) (bitD (.var 10) (.var 0))))))

def carryCoreD3506:DFormula:=
 dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 0)) (nTerm3101 22)))
  (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 0)) (.var 10)))
   (dand (bitD (.var 8) (candHeadT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 0)) (.succ (.var 0))))
    (dand (markerD3506 (.var 8) (carryCellT3506 .zero))
     (dand (markerD3506 (.var 8) (carryCellT3506 (.succ (.var 2)))) carryPayloadD3506))))

def carryD3506:DFormula:=.imp (dle (.var 0) (.var 1)) carryCoreD3506

theorem carryExact3506(k limit width q b n T start W x ip:A.α):
 feval E (Arithmetic.push k (carryEnv3506 A limit width q b n T start W x ip)) carryD3506↔
 (leP A k limit→CarryFrame3506 A P q b n T (A.add start k) W x width k ip):=by
 unfold carryD3506
 change (feval E _ (dle _ _)→feval E _ carryCoreD3506)↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold carryCoreD3506 CarryFrame3506 CarryTape3506
 rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P]
 apply and_congr (by simp only [Arithmetic.teval,scEq3005 A P];rfl)
 rw [Arithmetic.dand_eval,markerExact3506 A P,carryCellT3506,candCellTExact3402 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,markerExact3506 A P,carryCellT3506,candCellTExact3402 A P]
 apply and_congr (by simp only [Arithmetic.teval,scEq3005 A P];rfl)
 unfold carryPayloadD3506
 change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (carryEnv3506 A limit width q b n T start W x ip))) (dlt _ _)→
  feval E _ (dand _ _))↔_
 apply forall_congr';intro p
 rw [Arithmetic.dlt_eval E H];apply imp_congr Iff.rfl
 rw [Arithmetic.dand_eval,iffDExact3402 A P,Arithmetic.dand_eval]
 change (¬feval E _ (bitD _ _)∧(feval E _ (bitD _ _)↔¬feval E _ (dlt _ _)∧feval E _ (bitD _ _)))↔_
 simp only [Arithmetic.dlt_eval E H,bitD_internal E H Q,carryPayloadT3506,candCellTExact3402 A P,Arithmetic.teval,scEq3005 A P]
 rfl

#print axioms markerExact3506
#print axioms carryExact3506
end ATG.PAResearch.L3506
