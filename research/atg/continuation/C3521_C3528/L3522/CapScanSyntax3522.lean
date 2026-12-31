import CapRow3522
import CandidateSyntax3402
import MeasureSyntax3386
namespace ATG.PAResearch.L3522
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
local notation "J" => num M 4

def capHeadT3522(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 4) (.add T (nTerm3101 1))) p))
def capCellT3522(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 4) (.add T (nTerm3101 1))) p)))

theorem capHeadExact3522(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (capHeadT3522 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [capHeadT3522,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

theorem capCellExact3522(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (capCellT3522 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [capCellT3522,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- Constant cap tape relative to an original genuine row.
def CapEcho3522(q b n T origin row W state ip h:A.α):Prop:=
 (M).bit (stateAtI M q b n T row state) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row J h) W∧
 ∀p,leP A p T→
  ((M).bit (cellAtI M q b n T origin J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
  ((M).bit (sc M (cellAtI M q b n T origin J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

-- [h,k,L,q,b,n,T,start,origin,W,state,ip,h0]; bound p prepended.
def capOldT3522:PATerm:=capCellT3522 (.var 4) (.var 5) (.var 6) (.var 7) (.var 9) (.var 0)
def capNewT3522:PATerm:=capCellT3522 (.var 4) (.var 5) (.var 6) (.var 7) (.add (.var 8) (.var 2)) (.var 0)
def capEqD3522:DFormula:=dand
 (iffD3402 (bitD (.var 10) capOldT3522) (bitD (.var 10) capNewT3522))
 (iffD3402 (bitD (.var 10) (.add capOldT3522 (nTerm3101 1)))
  (bitD (.var 10) (.add capNewT3522 (nTerm3101 1))))
def capTapeD3522:DFormula:=.all (.imp (dle (.var 0) (.var 7)) capEqD3522)
def capFrameD3522:DFormula:=dand
 (bitD (.var 9) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 10)))
 (dand (bitD (.var 9) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 11)))
  (dand (bitD (.var 9) (capHeadT3522 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0))) capTapeD3522))
def capBodyD3522(right:Bool):DFormula:=dand
 (if right then .eq (.var 0) (.add (.var 12) (.var 1)) else .eq (.add (.var 1) (.var 0)) (.var 12)) capFrameD3522
def capScanD3522(right:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (.ex (capBodyD3522 right))
def capEnv3522(A:Arithmetic.{0})(L q b n T start origin W state ip h0:A.α):A.Env:=
 fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else if j=4 then T else
 if j=5 then start else if j=6 then origin else if j=7 then W else if j=8 then state else if j=9 then ip else h0
def CapScan3522(right:Bool)(k q b n T start origin W state ip h0:A.α):Prop:=
 ∃h,(if right then h=A.add h0 k else A.add k h=h0)∧
 CapEcho3522 A P q b n T origin (A.add start k) W state ip h
theorem capScanExact3522(right:Bool)(k L q b n T start origin W state ip h0:A.α):
 feval E (Arithmetic.push k (capEnv3522 A L q b n T start origin W state ip h0)) (capScanD3522 right)↔
 (leP A k L→CapScan3522 A P right k q b n T start origin W state ip h0):=by
 unfold capScanD3522
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (capEnv3522 A L q b n T start origin W state ip h0))) (capBodyD3522 right))↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold CapScan3522
 apply exists_congr;intro h
 unfold capBodyD3522
 rw [Arithmetic.dand_eval]
 apply and_congr (by cases right <;> rfl)
 unfold capFrameD3522 CapEcho3522
 rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P];apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P];apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,bitD_internal E H Q,capHeadExact3522 A P];apply and_congr Iff.rfl
 unfold capTapeD3522
 change (∀p,feval E (Arithmetic.push p (Arithmetic.push h (Arithmetic.push k (capEnv3522 A L q b n T start origin W state ip h0)))) (dle _ _)→
  feval E _ capEqD3522)↔_
 apply forall_congr';intro p
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold capEqD3522
 rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
 simp only [bitD_internal E H Q,capOldT3522,capNewT3522,capCellExact3522 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms capHeadExact3522
#print axioms capCellExact3522
#print axioms capScanExact3522
end ATG.PAResearch.L3522
