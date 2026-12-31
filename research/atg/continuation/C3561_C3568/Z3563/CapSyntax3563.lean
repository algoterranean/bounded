import CapEntry3563
namespace ATG.PAResearch.Z3563
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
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

def CapWritten3563(j p base k:A.α):Prop:=j=num M 4∧leP A base p∧ltP A p (A.add base k)
def capWrittenD3563(j p base k:PATerm):DFormula:=
 dand (.eq j (nTerm3101 4)) (dand (dle base p) (dlt p (.add base k)))
include P in
theorem capWrittenExact3563(ρ:A.Env)(j p base k:PATerm):
 feval E ρ (capWrittenD3563 j p base k)↔CapWritten3563 A P (teval E ρ j) (teval E ρ p) (teval E ρ base) (teval E ρ k):=by
 unfold capWrittenD3563 CapWritten3563
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H]
 change (teval E ρ j=teval E ρ (nTerm3101 4)∧_)↔_
 rw [nTermEval3101 A P];rfl

def CapCell3563(q b n T start W base k j p:A.α):Prop:=
 if CapWritten3563 A P j p base k then
   ¬(M).bit (cellAtI M q b n T (A.add start k) j p) W∧
   (M).bit (sc M (cellAtI M q b n T (A.add start k) j p)) W
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [p,j,k,base,q,b,n,T,start,W]
def capOldCellT3563:PATerm:=allCellT3539 (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 1) (.var 0)
def capNewCellT3563:PATerm:=allCellT3539 (.var 4) (.var 5) (.var 6) (.var 7) (.add (.var 8) (.var 2)) (.var 1) (.var 0)
def capCellD3563:DFormula:=
 dor (dand (capWrittenD3563 (.var 1) (.var 0) (.var 3) (.var 2))
   (dand (.neg (bitD (.var 9) capNewCellT3563)) (bitD (.var 9) (.succ capNewCellT3563))))
 (dand (.neg (capWrittenD3563 (.var 1) (.var 0) (.var 3) (.var 2)))
   (pairEchoD3547 (.var 9) capOldCellT3563 capNewCellT3563))
include P in
theorem capCellExact3563(ρ:A.Env):
 feval E ρ capCellD3563↔CapCell3563 A P (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 3) (ρ 2) (ρ 1) (ρ 0):=by
 unfold capCellD3563 CapCell3563
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,capWrittenExact3563 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((CapWritten3563 A P (ρ 1) (ρ 0) (ρ 3) (ρ 2)∧(¬feval E ρ (bitD _ _)∧feval E ρ (bitD _ _)))∨
   (¬feval E ρ (capWrittenD3563 _ _ _ _)∧_))↔_
 simp only [capWrittenExact3563 A P,bitD_internal E H Q,capOldCellT3563,capNewCellT3563,allCellExact3539 A P,Arithmetic.teval,scEq3005 A P]
 by_cases h:CapWritten3563 A P (ρ 1) (ρ 0) (ρ 3) (ρ 2) <;> simp [h] <;> rfl

def CapPacket3563(q b n T start W base k:A.α):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) (num M capCopy3563)) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 1) (A.succ k)) W∧
 leP A (A.add base k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 4) (A.add base k)) W∧
 (∀j,ltP A j (num M 5)→j≠num M 1→j≠num M 4→∃h,leP A h T∧
   (M).bit (headAtI M q b n T start j h) W∧(M).bit (headAtI M q b n T (A.add start k) j h) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→CapCell3563 A P q b n T start W base k j p
-- [k,base,q,b,n,T,start,W], followed by j,h or j,p
def capNowT3563:PATerm:=.add (.var 6) (.var 0)
def capHeadsD3563:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5))
 (.imp (.neg (.eq (.var 0) (nTerm3101 1))) (.imp (.neg (.eq (.var 0) (nTerm3101 4))) (.ex
  (dand (dle (.var 0) (.var 7))
   (dand (bitD (.var 9) (allHeadT3539 (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 1) (.var 0)))
    (bitD (.var 9) (allHeadT3539 (.var 4) (.var 5) (.var 6) (.var 7) (.add (.var 8) (.var 2)) (.var 1) (.var 0)))))))))
def capCellsD3563:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 7)) capCellD3563)))
def capPacketD3563:DFormula:=
 dand (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) capNowT3563 (nTerm3101 capCopy3563)))
 (dand (bitD (.var 7) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) capNowT3563 .zero))
 (dand (dle (.succ (.var 0)) (.var 5))
 (dand (bitD (.var 7) (allHeadT3539 (.var 2) (.var 3) (.var 4) (.var 5) capNowT3563 (nTerm3101 1) (.succ (.var 0))))
 (dand (dle (.add (.var 1) (.var 0)) (.var 5))
 (dand (bitD (.var 7) (allHeadT3539 (.var 2) (.var 3) (.var 4) (.var 5) capNowT3563 (nTerm3101 4) (.add (.var 1) (.var 0))))
 (dand capHeadsD3563 capCellsD3563))))))
def capEnv3563(base q b n T start W:A.α):A.Env:=fun j=>match j with |0=>base|1=>q|2=>b|3=>n|4=>T|5=>start|_=>W
include P in
theorem capPacketExact3563(q b n T start W base k:A.α):
 feval E (push k (capEnv3563 A base q b n T start W)) capPacketD3563↔CapPacket3563 A P q b n T start W base k:=by
 unfold capPacketD3563 CapPacket3563
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,capNowT3563,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold capHeadsD3563
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→feval E _ (.neg (.eq _ _))→∃h,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold capCellsD3563
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ capCellD3563)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,capCellExact3563 A P,Arithmetic.teval,nTermEval3101 A P];rfl

def capTrimMap3563:TS:=fun j=>match j with |0=>.var 0|1=>.var 1|2=>.var 2|3=>.var 3|4=>.var 4|5=>.var 5|6=>.var 6|_=>.var 7
def capGuardD3563:DFormula:=.imp (dle (.var 0) (.var 8)) (substF capTrimMap3563 capPacketD3563)
def capBoundEnv3563(base q b n T start W a:A.α):A.Env:=fun j=>match j with |0=>base|1=>q|2=>b|3=>n|4=>T|5=>start|6=>W|_=>a
include P in
theorem capGuardExact3563(q b n T start W base a k:A.α):
 feval E (push k (capBoundEnv3563 A base q b n T start W a)) capGuardD3563↔
 (leP A k a→CapPacket3563 A P q b n T start W base k):=by
 unfold capGuardD3563
 change (feval E _ (dle _ _)→feval E _ (substF capTrimMap3563 capPacketD3563))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (push k (capBoundEnv3563 A base q b n T start W a)) capTrimMap3563=push k (capEnv3563 A base q b n T start W):=by
   funext j;rcases j with _|_|_|_|_|_|_|j <;> rfl
 rw [he];exact capPacketExact3563 A P q b n T start W base k
#print axioms capWrittenExact3563
#print axioms capCellExact3563
#print axioms capPacketExact3563
#print axioms capGuardExact3563
end ATG.PAResearch.Z3563
