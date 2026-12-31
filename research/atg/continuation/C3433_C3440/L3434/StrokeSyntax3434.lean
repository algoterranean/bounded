import RewSyntax3434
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

-- [k,L,q,b,n,T,start,origin,W,state,ip,h].
def tripleAtT3434(x k:PATerm):PATerm:=.add x (.mul (nTerm3101 3) k)
noncomputable def tripleAt3434(x k:A.α):A.α:=A.add x (A.mul (num M 3) k)
-- With bounded comparison p: [p,k,L,q,b,n,T,start,origin,W,state,ip,h].
def strokeOldT3434:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.var 8) (.var 0)
def strokeNewT3434:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (tripleAtT3434 (.var 7) (.var 1)) (.var 0)
def strokeEqD3434:DFormula:=dand
  (iffD3402 (bitD (.var 9) strokeOldT3434) (bitD (.var 9) strokeNewT3434))
  (iffD3402 (bitD (.var 9) (.add strokeOldT3434 (nTerm3101 1)))
    (bitD (.var 9) (.add strokeNewT3434 (nTerm3101 1))))
def strokeTapeD3434:DFormula:=.all (.imp (dle (.var 0) (.var 6)) strokeEqD3434)
def strokeFrameD3434:DFormula:=dand
    (bitD (.var 8) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (tripleAtT3434 (.var 6) (.var 0)) (.var 9)))
    (dand (bitD (.var 8) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) (tripleAtT3434 (.var 6) (.var 0)) (tripleAtT3434 (.var 10) (.var 0))))
      (dand (bitD (.var 8) (candHeadT3402 (.var 2) (.var 3) (.var 4) (.var 5) (tripleAtT3434 (.var 6) (.var 0)) (.add (.var 11) (.var 0))))
        strokeTapeD3434))
def strokeD3434:DFormula:=.imp (dle (.var 0) (.var 1)) strokeFrameD3434
def strokeEnv3434(A:Arithmetic.{0})(L q b n T start origin W state ip h:A.α):A.Env:=
  fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
    if j=4 then T else if j=5 then start else if j=6 then origin else if j=7 then W else if j=8 then state else if j=9 then ip else h
def StrokeCore3434(k q b n T start origin W state ip h:A.α):Prop:=
  EchoFrame3426 A P q b n T origin (tripleAt3434 A P start k) W state (tripleAt3434 A P ip k) (A.add h k)

theorem tripleAtExact3434(ρ:A.Env)(x k:PATerm):
    teval E ρ (tripleAtT3434 x k)=tripleAt3434 A P (teval E ρ x) (teval E ρ k):=by
  simp only [tripleAtT3434,tripleAt3434,Arithmetic.teval,nTermEval3101 A P];rfl

theorem strokeExact3434(k L q b n T start origin W state ip h:A.α):
    feval E (Arithmetic.push k (strokeEnv3434 A L q b n T start origin W state ip h)) strokeD3434↔
    (leP A k L→StrokeCore3434 A P k q b n T start origin W state ip h):=by
  unfold strokeD3434
  change (feval E _ (dle _ _)→feval E _ strokeFrameD3434)↔_
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold StrokeCore3434 strokeFrameD3434 EchoFrame3426
  rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,tripleAtExact3434 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P,tripleAtExact3434 A P,tripleAtExact3434 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P,tripleAtExact3434 A P]
  apply and_congr Iff.rfl
  unfold strokeTapeD3434
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (strokeEnv3434 A L q b n T start origin W state ip h))) (dle _ _)→feval E _ strokeEqD3434)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold strokeEqD3434
  rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
  simp only [bitD_internal E H Q,strokeOldT3434,strokeNewT3434,candCellTExact3402 A P,tripleAtExact3434 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms tripleAtExact3434
#print axioms strokeExact3434
end ATG.PAResearch.L3434
