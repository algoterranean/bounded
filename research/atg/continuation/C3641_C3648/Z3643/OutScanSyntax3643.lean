import LaneIP3579
open ATG.PAResearch.Z3579
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3571
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "push" => Arithmetic.push

def outclock3643:Nat:=189
def outclockBack3643:Nat:=202
def stateCheck3579:Nat:=229
def outclockTimeout3643:Nat:=203
def outClockScan3643(right:Bool)(q b n T start W s ip L k h:A.α):Prop:=
 (if right then A.add L k=h else A.add k h=L)∧
 (M).bit (stateAtI M q b n T (A.add start k) s) W∧
 (M).bit (inputAtI M q b n T (A.add start k) ip) W∧
 leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 2) h) W∧
 (∀j,ltP A j (num M 5)→j≠num M 2→∃u,leP A u T∧
   (M).bit (headAtI M q b n T start j u) W∧(M).bit (headAtI M q b n T (A.add start k) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [h,k,L,N,q,b,n,T,start,W,state,ip]
def outclockHeadsD3643:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5)) (.imp (.neg (.eq (.var 0) (nTerm3101 2))) (.ex
 (dand (dle (.var 0) (.var 9))
 (dand (bitD (.var 11) (allHeadT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 1) (.var 0)))
        (bitD (.var 11) (allHeadT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 3)) (.var 1) (.var 0))))))))
def outclockCellsD3643:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 9))
 (pairEchoD3547 (.var 11)
   (allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 1) (.var 0))
   (allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 3)) (.var 1) (.var 0))))))
def outclockNowT3643:PATerm:=.add (.var 8) (.var 1)
def outclockPacketD3643(right:Bool):DFormula:=
 dand (if right then .eq (.add (.var 2) (.var 1)) (.var 0) else .eq (.add (.var 1) (.var 0)) (.var 2))
 (dand (bitD (.var 9) (stateT3346 (.var 4) (.var 5) (.var 6) (.var 7) outclockNowT3643 (.var 10)))
 (dand (bitD (.var 9) (inputT3386 (.var 4) (.var 5) (.var 6) (.var 7) outclockNowT3643 (.var 11)))
 (dand (dle (.var 0) (.var 7))
 (dand (bitD (.var 9) (allHeadT3539 (.var 4) (.var 5) (.var 6) (.var 7) outclockNowT3643 (nTerm3101 2) (.var 0)))
 (dand outclockHeadsD3643 outclockCellsD3643)))))
def outclockEnv3643(L N q b n T start W s ip:A.α):A.Env:=fun j=>match j with |0=>L|1=>N|2=>q|3=>b|4=>n|5=>T|6=>start|7=>W|8=>s|_=>ip

include P in
theorem outclockPacketExact3643(right:Bool)(q b n T start W s ip L N k h:A.α):
 feval E (push h (push k (outclockEnv3643 A L N q b n T start W s ip))) (outclockPacketD3643 right)↔
 outClockScan3643 A P right q b n T start W s ip L k h:=by
 unfold outclockPacketD3643 outClockScan3643
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,outclockNowT3643,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr
 · cases right <;> rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold outclockHeadsD3643
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃u,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold outclockCellsD3643
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (pairEchoD3547 _ _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,pairEchoExact3547 A P,allCellExact3539 A P,Arithmetic.teval,nTermEval3101 A P];rfl
def outclockGuardD3643(right:Bool):DFormula:=.imp (dle (.var 0) (.var 2)) (.ex (outclockPacketD3643 right))
include P in
theorem outclockGuardExact3643(right:Bool)(q b n T start W s ip L N k:A.α):
 feval E (push k (outclockEnv3643 A L N q b n T start W s ip)) (outclockGuardD3643 right)↔
 (leP A k N→∃h,outClockScan3643 A P right q b n T start W s ip L k h):=by
 unfold outclockGuardD3643
 change (feval E _ (dle _ _)→∃h,feval E _ (outclockPacketD3643 right))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 apply exists_congr;intro h;exact outclockPacketExact3643 A P right q b n T start W s ip L N k h
#print axioms outclockPacketExact3643
#print axioms outclockGuardExact3643
end ATG.PAResearch.Z3643
