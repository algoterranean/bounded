import TailRow3514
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
local notation "J" => num M 2

-- free [k,L,q,b,n,T,start,W,p]. Each fixed cell location
-- has a literal arithmetic invariant relative to origin.
def tailOldT3514:PATerm:=candCellT3402 (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8)
def tailNewT3514:PATerm:=candCellT3402 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)
def tailCoreD3514:DFormula:=dand
 (iffD3402 (bitD (.var 7) tailOldT3514) (bitD (.var 7) tailNewT3514))
 (iffD3402 (bitD (.var 7) (.add tailOldT3514 (nTerm3101 1)))
   (bitD (.var 7) (.add tailNewT3514 (nTerm3101 1))))
def tailD3514:DFormula:=.imp (dle (.var 0) (.var 1)) tailCoreD3514
def tailEnv3514(A:Arithmetic.{0})(L q b n T start W p:A.α):A.Env:=
 fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
 if j=4 then T else if j=5 then start else if j=6 then W else p
def TailEq3514(q b n T start row W p:A.α):Prop:=
 ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
 ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)
theorem tailExact3514(k L q b n T start W p:A.α):
 feval E (Arithmetic.push k (tailEnv3514 A L q b n T start W p)) tailD3514↔
 (leP A k L→TailEq3514 A P q b n T start (A.add start k) W p):=by
 unfold tailD3514
 change (feval E _ (dle _ _)→feval E _ tailCoreD3514)↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold tailCoreD3514 TailEq3514
 rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
 simp only [bitD_internal E H Q,tailOldT3514,tailNewT3514,candCellTExact3402 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms tailExact3514
end ATG.PAResearch.L3514
