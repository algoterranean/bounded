import QuietTapeRow3538
import CandidateSyntax3402
import MeasureSyntax3386
namespace ATG.PAResearch.L3538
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

def quietHeadT3538(j:Nat)(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 j) (.add T (nTerm3101 1))) p))
def quietCellT3538(j:Nat)(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 j) (.add T (nTerm3101 1))) p)))

theorem quietHeadExact3538(ρ:A.Env)(j:Nat)(q b n T i p:PATerm):
    teval E ρ (quietHeadT3538 j q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (num M j) (teval E ρ p):=by
  simp only [quietHeadT3538,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

theorem quietCellExact3538(ρ:A.Env)(j:Nat)(q b n T i p:PATerm):
    teval E ρ (quietCellT3538 j q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (num M j) (teval E ρ p):=by
  simp only [quietCellT3538,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- [k,L,q,b,n,T,start,W,h]; additional binder p.
def quietOldT3538(j:Nat):PATerm:=quietCellT3538 j (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
def quietNewT3538(j:Nat):PATerm:=quietCellT3538 j (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def quietEqD3538(j:Nat):DFormula:=dand
 (iffD3402 (bitD (.var 8) (quietOldT3538 j)) (bitD (.var 8) (quietNewT3538 j)))
 (iffD3402 (bitD (.var 8) (.add (quietOldT3538 j) (nTerm3101 1)))
   (bitD (.var 8) (.add (quietNewT3538 j) (nTerm3101 1))))
def quietTapeD3538(j:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 6)) (quietEqD3538 j))
def quietHeadD3538(j:Nat)(stay:Bool):DFormula:=
 if stay then bitD (.var 7) (quietHeadT3538 j (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8))
 else .eq .zero .zero
def quietCoreD3538(j:Nat)(stay:Bool):DFormula:=dand (quietTapeD3538 j) (quietHeadD3538 j stay)
def quietD3538(j:Nat)(stay:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (quietCoreD3538 j stay)
def quietEnv3538(A:Arithmetic.{0})(L q b n T start W h:A.α):A.Env:=
 fun i=>if i=0 then L else if i=1 then q else if i=2 then b else if i=3 then n else
 if i=4 then T else if i=5 then start else if i=6 then W else h
def QuietFrame3538(q b n T start row W h:A.α)(j:Nat)(stay:Bool):Prop:=
 QuietCells3538 A P q b n T start row W (num M j)∧
 (stay=true→(M).bit (headAtI M q b n T row (num M j) h) W)
theorem quietHeadDExact3538(ρ:A.Env)(j:Nat)(stay:Bool):
 feval E ρ (quietHeadD3538 j stay)↔
 (stay=true→(M).bit (headAtI M (ρ 2) (ρ 3) (ρ 4) (ρ 5) (A.add (ρ 6) (ρ 0)) (num M j) (ρ 8)) (ρ 7)):=by
 cases stay
 · simp [quietHeadD3538,Arithmetic.feval]
 · unfold quietHeadD3538
   rw [if_pos rfl,bitD_internal E H Q,quietHeadExact3538 A P]
   simp only [true_implies,Arithmetic.teval]
   rfl
theorem quietExact3538(k L q b n T start W h:A.α)(j:Nat)(stay:Bool):
 feval E (Arithmetic.push k (quietEnv3538 A L q b n T start W h)) (quietD3538 j stay)↔
 (leP A k L→QuietFrame3538 A P q b n T start (A.add start k) W h j stay):=by
 unfold quietD3538
 change (feval E _ (dle _ _)→feval E _ (quietCoreD3538 _ _))↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold quietCoreD3538 QuietFrame3538
 rw [Arithmetic.dand_eval,quietHeadDExact3538 A P];apply and_congr _ Iff.rfl
 unfold quietTapeD3538 QuietCells3538
 change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (quietEnv3538 A L q b n T start W h))) (dle _ _)→feval E _ (quietEqD3538 j))↔_
 apply forall_congr';intro p
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold quietEqD3538
 rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
 simp only [bitD_internal E H Q,quietOldT3538,quietNewT3538,quietCellExact3538 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms quietHeadExact3538
#print axioms quietCellExact3538
#print axioms quietHeadDExact3538
#print axioms quietExact3538
end ATG.PAResearch.L3538
