import WidthRow3514
import BackWidthSyntax3394
import CandidateSyntax3402
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394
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
local notation "J" => num M 3

-- free [k,s,q,b,n,T,start,W,h], bound p increases all positions.
def widthStableCellOldT3514:PATerm:=cellT3386 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
def widthStableCellNewT3514:PATerm:=cellT3386 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def widthStableBothD3514:DFormula:=dand
  (iffD3402 (bitD (.var 8) widthStableCellOldT3514) (bitD (.var 8) widthStableCellNewT3514))
  (iffD3402 (bitD (.var 8) (.add widthStableCellOldT3514 (nTerm3101 1)))
     (bitD (.var 8) (.add widthStableCellNewT3514 (nTerm3101 1))))
def widthStableCellsD3514:DFormula:=.all (.imp (dle (.var 0) (.var 6)) widthStableBothD3514)
def widthStableCoreD3514:DFormula:=dand
  (bitD (.var 7) (headT3386 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (.var 8))) widthStableCellsD3514
def widthStableD3514:DFormula:=.imp (dle (.var 0) (.var 1)) widthStableCoreD3514

def widthStableEnv3514(A:Arithmetic.{0})(s q b n T start W h:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then q else if i=2 then b else if i=3 then n else
    if i=4 then T else if i=5 then start else if i=6 then W else h
def WidthStable3514(q b n T start row W h:A.α):Prop:=
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→
    ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
    ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

theorem widthStableExact3514(k s q b n T start W h:A.α):
    feval E (Arithmetic.push k (widthStableEnv3514 A s q b n T start W h)) widthStableD3514↔
      (leP A k s→WidthStable3514 A P q b n T start (A.add start k) W h):=by
  unfold widthStableD3514
  change (feval E _ (dle _ _)→feval E _ widthStableCoreD3514)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold widthStableCoreD3514 WidthStable3514
  rw [Arithmetic.dand_eval,bitD_internal E H Q,headTExact3386 A P]
  apply and_congr Iff.rfl
  unfold widthStableCellsD3514
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (widthStableEnv3514 A s q b n T start W h)))
    (dle _ _)→feval E _ widthStableBothD3514)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold widthStableBothD3514
  rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
  simp only [bitD_internal E H Q,widthStableCellOldT3514,widthStableCellNewT3514,
    cellTExact3386 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
#print axioms widthStableExact3514
end ATG.PAResearch.L3514
