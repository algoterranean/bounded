import CopyRow3539
import CapScanSyntax3522
import FrozenBridge3468
namespace ATG.PAResearch.Z3539
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.D3468
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "push" => Arithmetic.push

def allHeadT3539(q b n T i j p:PATerm):PATerm:=
 .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul j (.add T (nTerm3101 1))) p))
def allCellT3539(q b n T i j p:PATerm):PATerm:=
 .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul j (.add T (nTerm3101 1))) p)))
include P in
theorem allHeadExact3539(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (allHeadT3539 q b n T i j p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ p):=by
 simp only [allHeadT3539,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
 unfold headAtI rowBaseI rowSizeI sc
 rw [show num M 1=(M).one from zero_add A C _];rfl
include P in
theorem allCellExact3539(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (allCellT3539 q b n T i j p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ p):=by
 simp only [allCellT3539,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
 unfold cellAtI rowBaseI rowSizeI sc
 rw [show num M 1=(M).one from zero_add A C _];rfl

noncomputable def echoH3539(H0:A.α→A.α)(k:A.α):A.α→A.α:=fun j=>if j=A.zero then A.add (H0 j) k else H0 j
def Echo3539(q b n T start W s k:A.α):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) s) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 (∀j,ltP A j (num M 5)→∃h,leP A h T∧(M).bit (headAtI M q b n T start j h) W∧
   let h':=if j=A.zero then A.add h k else h
   leP A h' T∧(M).bit (headAtI M q b n T (A.add start k) j h') W)∧
 (∀j p,ltP A j (num M 5)→leP A p T→
   ((M).bit (cellAtI M q b n T start j p) W↔(M).bit (cellAtI M q b n T (A.add start k) j p) W)∧
   ((M).bit (sc M (cellAtI M q b n T start j p)) W↔(M).bit (sc M (cellAtI M q b n T (A.add start k) j p)) W))

-- Free [k,q,b,n,T,start,W,s]. Under j and h: h0,j1,k2,q3,b4,n5,T6,start7,W8,s9.
def headEchoCase3539(h:PATerm):DFormula:=
 dand (dle h (.var 6)) (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 2)) (.var 1) h))
def echoHeadsD3539:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5)) (.ex
 (dand (dle (.var 0) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) (.var 0)))
   (dor (dand (.eq (.var 1) .zero) (headEchoCase3539 (.add (.var 0) (.var 2))))
        (dand (.neg (.eq (.var 1) .zero)) (headEchoCase3539 (.var 0))))))))
def echoOriginCellT3539:PATerm:=allCellT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) (.var 0)
def echoCurrentCellT3539:PATerm:=allCellT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 2)) (.var 1) (.var 0)
def echoCellsD3539:DFormula:=.all (.all (.imp (dand (dlt (.var 1) (nTerm3101 5)) (dle (.var 0) (.var 6)))
 (dand (iffD3402 (bitD (.var 8) echoOriginCellT3539) (bitD (.var 8) echoCurrentCellT3539))
       (iffD3402 (bitD (.var 8) (.succ echoOriginCellT3539)) (bitD (.var 8) (.succ echoCurrentCellT3539))))))
def echoD3539:DFormula:=
 dand (bitD (.var 6) (stateT3346 (.var 1) (.var 2) (.var 3) (.var 4) (.add (.var 5) (.var 0)) (.var 7)))
 (dand (bitD (.var 6) (inputT3386 (.var 1) (.var 2) (.var 3) (.var 4) (.add (.var 5) (.var 0)) .zero))
 (dand echoHeadsD3539 echoCellsD3539))
def echoEnv3539(q b n T start W s:A.α):A.Env:=fun j=>match j with |0=>q|1=>b|2=>n|3=>T|4=>start|5=>W|_=>s

include P in
theorem echoExact3539(q b n T start W s k:A.α):
 feval E (push k (echoEnv3539 A q b n T start W s)) echoD3539↔Echo3539 A P q b n T start W s k:=by
 unfold echoD3539 Echo3539
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,Arithmetic.teval,Arithmetic.push,echoEnv3539]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold echoHeadsD3539
   change (∀j,feval E _ (dlt _ _)→∃h,feval E (push h (push j (push k (echoEnv3539 A q b n T start W s)))) (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   apply forall_congr';intro j;apply imp_congr_right;intro _
   apply exists_congr;intro h
   apply and_congr Iff.rfl;apply and_congr Iff.rfl
   unfold headEchoCase3539
   simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval]
   change ((j=A.zero∧leP A (A.add h k) T∧(M).bit (headAtI M q b n T (A.add start k) j (A.add h k)) W)∨
     (¬j=A.zero∧leP A h T∧(M).bit (headAtI M q b n T (A.add start k) j h) W))↔_
   by_cases hj:j=A.zero <;> simp [hj]
 · unfold echoCellsD3539
   change (∀j p,feval E _ (dand _ _)→feval E (push p (push j (push k (echoEnv3539 A q b n T start W s)))) (dand _ _))↔_
   simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,Arithmetic.teval,nTermEval3101 A P]
   apply forall_congr';intro j;apply forall_congr';intro p
   rw [←and_imp]
   apply imp_congr_right;intro _
   unfold iffD3402 echoOriginCellT3539 echoCurrentCellT3539
   simp only [Arithmetic.dand_eval]
   change (((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))∧
     ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _))))↔_
   simp only [bitD_internal E H Q,Arithmetic.teval,allCellExact3539 A P,scEq3005 A P]
   exact and_congr iff_iff_implies_and_implies.symm iff_iff_implies_and_implies.symm

#print axioms allHeadExact3539
#print axioms allCellExact3539
#print axioms echoExact3539
end ATG.PAResearch.Z3539
