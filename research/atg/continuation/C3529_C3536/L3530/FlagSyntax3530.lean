import FlagRow3530
import CapScanSyntax3522
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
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
local notation "J" => num M 0

def flagHeadT3530(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 0) (.add T (nTerm3101 1))) p))
def flagCellT3530(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 0) (.add T (nTerm3101 1))) p)))

theorem flagHeadExact3530(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (flagHeadT3530 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [flagHeadT3530,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

theorem flagCellExact3530(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (flagCellT3530 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [flagCellT3530,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- free [k,L,q,b,n,T,start,W,h].
def flagCoreD3530:DFormula:=dand
 (bitD (.var 7) (flagHeadT3530 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand (.neg (bitD (.var 7) (flagCellT3530 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8))))
  (.neg (bitD (.var 7) (.add (flagCellT3530 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)) (nTerm3101 1)))))
def flagD3530:DFormula:=.imp (dle (.var 0) (.var 1)) flagCoreD3530
def flagEnv3530(A:Arithmetic.{0})(L q b n T start W h:A.α):A.Env:=
 fun i=>if i=0 then L else if i=1 then q else if i=2 then b else if i=3 then n else
 if i=4 then T else if i=5 then start else if i=6 then W else h
theorem flagExact3530(k L q b n T start W h:A.α):
 feval E (Arithmetic.push k (flagEnv3530 A L q b n T start W h)) flagD3530↔
 (leP A k L→FlagZero3530 A P q b n T (A.add start k) W h):=by
 unfold flagD3530
 change (feval E _ (dle _ _)→feval E _ flagCoreD3530)↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold flagCoreD3530 FlagZero3530
 rw [Arithmetic.dand_eval,bitD_internal E H Q,flagHeadExact3530 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval]
 change (¬feval E _ (bitD _ _)∧¬feval E _ (bitD _ _))↔_
 simp only [bitD_internal E H Q,flagCellExact3530 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _]
 have h01:num M 0≠num M 1:=fun h=>(by decide : (0:Nat)≠1) ((numEq3370 A P 0 1).mp h)
 have h02:num M 0≠num M 2:=fun h=>(by decide : (0:Nat)≠2) ((numEq3370 A P 0 2).mp h)
 unfold pairAtI
 have h01':num M 0≠(M).one:=by rw [oneNum3370 A P];exact h01
 simp only [h01',h02,false_and,or_false,true_and,show (M).zero=num M 0 from rfl]
 rfl
#print axioms flagHeadExact3530
#print axioms flagCellExact3530
#print axioms flagExact3530
end ATG.PAResearch.L3530
