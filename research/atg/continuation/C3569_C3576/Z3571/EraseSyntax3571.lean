import ClearEntry3563
namespace ATG.PAResearch.Z3571
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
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

def CapErased3571(j p h a:A.α):Prop:=j=num M 1∧ltP A h p∧leP A p a
def capErasedD3571(j p h a:PATerm):DFormula:=
 dand (.eq j (nTerm3101 1)) (dand (dlt h p) (dle p a))
include P in
theorem capErasedExact3571(ρ:A.Env)(j p h a:PATerm):
 feval E ρ (capErasedD3571 j p h a)↔CapErased3571 A P (teval E ρ j) (teval E ρ p) (teval E ρ h) (teval E ρ a):=by
 unfold capErasedD3571 CapErased3571
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H]
 change (teval E ρ j=teval E ρ (nTerm3101 1)∧_)↔_
 rw [nTermEval3101 A P];rfl

def EraseCell3571(q b n T start W a k h j p:A.α):Prop:=
 if CapErased3571 A P j p h a then
   ¬(M).bit (cellAtI M q b n T (A.add start k) j p) W∧
   ¬(M).bit (sc M (cellAtI M q b n T (A.add start k) j p)) W
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [p,j,h,k,a,q,b,n,T,start,W]
def eraseOldCellT3571:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)
def eraseNewCellT3571:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.add (.var 9) (.var 3)) (.var 1) (.var 0)
def eraseCellD3571:DFormula:=
 dor (dand (capErasedD3571 (.var 1) (.var 0) (.var 2) (.var 4))
   (dand (.neg (bitD (.var 10) eraseNewCellT3571)) (.neg (bitD (.var 10) (.succ eraseNewCellT3571)))))
 (dand (.neg (capErasedD3571 (.var 1) (.var 0) (.var 2) (.var 4)))
   (pairEchoD3547 (.var 10) eraseOldCellT3571 eraseNewCellT3571))
include P in
theorem eraseCellExact3571(ρ:A.Env):
 feval E ρ eraseCellD3571↔EraseCell3571 A P (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0):=by
 unfold eraseCellD3571 EraseCell3571
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,capErasedExact3571 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((CapErased3571 A P (ρ 1) (ρ 0) (ρ 2) (ρ 4)∧(¬feval E ρ (bitD _ _)∧¬feval E ρ (bitD _ _)))∨
   (¬feval E ρ (capErasedD3571 _ _ _ _)∧_))↔_
 simp only [capErasedExact3571 A P,bitD_internal E H Q,eraseOldCellT3571,eraseNewCellT3571,allCellExact3539 A P,Arithmetic.teval,scEq3005 A P]
 by_cases h:CapErased3571 A P (ρ 1) (ρ 0) (ρ 2) (ρ 4) <;> simp [h] <;> rfl

def ErasePacket3571(q b n T start W a k h:A.α):Prop:=
 A.add k h=a∧
 (M).bit (stateAtI M q b n T (A.add start k) (num M clearCapBack3563)) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 1) h) W∧
 (∀j,ltP A j (num M 5)→j≠num M 1→∃u,leP A u T∧
   (M).bit (headAtI M q b n T start j u) W∧(M).bit (headAtI M q b n T (A.add start k) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→EraseCell3571 A P q b n T start W a k h j p
-- [h,k,a,q,b,n,T,start,W]
def eraseNowT3571:PATerm:=.add (.var 7) (.var 1)
def eraseHeadsD3571:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5))
 (.imp (.neg (.eq (.var 0) (nTerm3101 1))) (.ex
  (dand (dle (.var 0) (.var 8))
   (dand (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)))
    (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.add (.var 9) (.var 3)) (.var 1) (.var 0))))))))
def eraseCellsD3571:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 8)) eraseCellD3571)))
def erasePacketD3571:DFormula:=
 dand (.eq (.add (.var 1) (.var 0)) (.var 2))
 (dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) eraseNowT3571 (nTerm3101 clearCapBack3563)))
 (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) eraseNowT3571 .zero))
 (dand (dle (.var 0) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) eraseNowT3571 (nTerm3101 1) (.var 0)))
 (dand eraseHeadsD3571 eraseCellsD3571)))))
def eraseEnv3571(a q b n T start W:A.α):A.Env:=fun j=>match j with |0=>a|1=>q|2=>b|3=>n|4=>T|5=>start|_=>W
include P in
theorem erasePacketExact3571(q b n T start W a k h:A.α):
 feval E (push h (push k (eraseEnv3571 A a q b n T start W))) erasePacketD3571↔ErasePacket3571 A P q b n T start W a k h:=by
 unfold erasePacketD3571 ErasePacket3571
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,eraseNowT3571,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold eraseHeadsD3571
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃h,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold eraseCellsD3571
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ eraseCellD3571)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,eraseCellExact3571 A P,Arithmetic.teval,nTermEval3101 A P];rfl

def eraseGuardD3571:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex erasePacketD3571)
include P in
theorem eraseGuardExact3571(q b n T start W a k:A.α):
 feval E (push k (eraseEnv3571 A a q b n T start W)) eraseGuardD3571↔
 (leP A k a→∃h,ErasePacket3571 A P q b n T start W a k h):=by
 unfold eraseGuardD3571
 change (feval E _ (dle _ _)→∃h,feval E _ erasePacketD3571)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 apply exists_congr;intro h;exact erasePacketExact3571 A P q b n T start W a k h
#print axioms capErasedExact3571
#print axioms eraseCellExact3571
#print axioms erasePacketExact3571
#print axioms eraseGuardExact3571
end ATG.PAResearch.Z3571
