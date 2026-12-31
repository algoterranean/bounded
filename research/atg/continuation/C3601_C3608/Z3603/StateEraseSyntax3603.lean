import DestSelected3595
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595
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

def StateErased3603(j p h L:A.α):Prop:=j=num M 4∧ltP A h p∧leP A p L
def stateErasedD3603(j p h L:PATerm):DFormula:=
 dand (.eq j (nTerm3101 4)) (dand (dlt h p) (dle p L))
include P in
theorem stateErasedExact3603(ρ:A.Env)(j p h L:PATerm):
 feval E ρ (stateErasedD3603 j p h L)↔StateErased3603 A P (teval E ρ j) (teval E ρ p) (teval E ρ h) (teval E ρ L):=by
 unfold stateErasedD3603 StateErased3603
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H]
 change (teval E ρ j=teval E ρ (nTerm3101 4)∧_)↔_
 rw [nTermEval3101 A P];rfl
def StateEraseCell3603(q b n T start W L k h j p:A.α):Prop:=
 if StateErased3603 A P j p h L then
  ¬(M).bit (cellAtI M q b n T (A.add start k) j p) W∧
  ¬(M).bit (sc M (cellAtI M q b n T (A.add start k) j p)) W
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [p,j,h,k,L,N,q,b,n,T,start,W,state,ip]
def eraseOldCellT3603:PATerm:=allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 1) (.var 0)
def eraseNewCellT3603:PATerm:=allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 3)) (.var 1) (.var 0)
def stateEraseCellD3603:DFormula:=
 dor (dand (stateErasedD3603 (.var 1) (.var 0) (.var 2) (.var 4))
   (dand (.neg (bitD (.var 11) eraseNewCellT3603)) (.neg (bitD (.var 11) (.succ eraseNewCellT3603)))))
 (dand (.neg (stateErasedD3603 (.var 1) (.var 0) (.var 2) (.var 4))) (pairEchoD3547 (.var 11) eraseOldCellT3603 eraseNewCellT3603))
include P in
theorem stateEraseCellExact3603(ρ:A.Env):
 feval E ρ stateEraseCellD3603↔StateEraseCell3603 A P (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0):=by
 unfold stateEraseCellD3603 StateEraseCell3603
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,stateErasedExact3603 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((StateErased3603 A P (ρ 1) (ρ 0) (ρ 2) (ρ 4)∧(¬feval E ρ (bitD _ _)∧¬feval E ρ (bitD _ _)))∨
   (¬feval E ρ (stateErasedD3603 _ _ _ _)∧_))↔_
 simp only [stateErasedExact3603 A P,bitD_internal E H Q,eraseOldCellT3603,eraseNewCellT3603,allCellExact3539 A P,Arithmetic.teval,scEq3005 A P]
 by_cases h:StateErased3603 A P (ρ 1) (ρ 0) (ρ 2) (ρ 4) <;> simp [h] <;> rfl

def StateErase3603(q b n T start W s ip L k h:A.α):Prop:=
 A.add k h=L∧(M).bit (stateAtI M q b n T (A.add start k) s) W∧
 (M).bit (inputAtI M q b n T (A.add start k) ip) W∧
 leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 4) h) W∧
 (∀j,ltP A j (num M 5)→j≠num M 4→∃u,leP A u T∧
   (M).bit (headAtI M q b n T start j u) W∧(M).bit (headAtI M q b n T (A.add start k) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→StateEraseCell3603 A P q b n T start W L k h j p
def stateEraseCellsD3603:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 9)) stateEraseCellD3603)))
-- Reuse literal clock head/time geometry with actual erasing cells.
def stateEraseD3603:DFormula:=
 dand (.eq (.add (.var 1) (.var 0)) (.var 2))
 (dand (bitD (.var 9) (stateT3346 (.var 4) (.var 5) (.var 6) (.var 7) clockNowT3579 (.var 10)))
 (dand (bitD (.var 9) (inputT3386 (.var 4) (.var 5) (.var 6) (.var 7) clockNowT3579 (.var 11)))
 (dand (dle (.var 0) (.var 7))
 (dand (bitD (.var 9) (allHeadT3539 (.var 4) (.var 5) (.var 6) (.var 7) clockNowT3579 (nTerm3101 4) (.var 0)))
 (dand clockHeadsD3579 stateEraseCellsD3603)))))
include P in
theorem stateEraseExact3603(q b n T start W s ip L N k h:A.α):
 feval E (push h (push k (clockEnv3579 A L N q b n T start W s ip))) stateEraseD3603↔
 StateErase3603 A P q b n T start W s ip L k h:=by
 unfold stateEraseD3603 StateErase3603
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,clockNowT3579,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold clockHeadsD3579
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃u,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold stateEraseCellsD3603
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ stateEraseCellD3603)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,stateEraseCellExact3603 A P,Arithmetic.teval,nTermEval3101 A P];rfl
def stateEraseGuardD3603:DFormula:=.imp (dle (.var 0) (.var 2)) (.ex stateEraseD3603)
include P in
theorem stateEraseGuardExact3603(q b n T start W s ip L N k:A.α):
 feval E (push k (clockEnv3579 A L N q b n T start W s ip)) stateEraseGuardD3603↔
 (leP A k N→∃h,StateErase3603 A P q b n T start W s ip L k h):=by
 unfold stateEraseGuardD3603
 change (feval E _ (dle _ _)→∃h,feval E _ stateEraseD3603)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _;apply exists_congr;intro h
 exact stateEraseExact3603 A P q b n T start W s ip L N k h
#print axioms stateErasedExact3603
#print axioms stateEraseCellExact3603
#print axioms stateEraseExact3603
#print axioms stateEraseGuardExact3603
end ATG.PAResearch.Z3603
