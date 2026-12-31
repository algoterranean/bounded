import DestPair3595
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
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

def DestRunCell3595(q b n T start W base k j p:A.α):Prop:=
 if CapWritten3563 A P j p base k then
   ¬(M).bit (cellAtI M q b n T (pairPos3587 A start k) j p) W∧
   (M).bit (sc M (cellAtI M q b n T (pairPos3587 A start k) j p)) W
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (pairPos3587 A start k) j p)
-- [p,j,k,codeBase,stateBase,q,b,n,T,start,W,ip]
def destRunOldT3595:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)
def destRunNewT3595:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (pairPosT3587 (.var 9) (.var 2)) (.var 1) (.var 0)
def destRunCellD3595:DFormula:=
 dor (dand (capWrittenD3563 (.var 1) (.var 0) (.var 4) (.var 2))
   (dand (.neg (bitD (.var 10) destRunNewT3595)) (bitD (.var 10) (.succ destRunNewT3595))))
 (dand (.neg (capWrittenD3563 (.var 1) (.var 0) (.var 4) (.var 2)))
   (pairEchoD3547 (.var 10) destRunOldT3595 destRunNewT3595))
include P in
theorem destRunCellExact3595(ρ:A.Env):
 feval E ρ destRunCellD3595↔DestRunCell3595 A P (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 4) (ρ 2) (ρ 1) (ρ 0):=by
 unfold destRunCellD3595 DestRunCell3595
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,capWrittenExact3563 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((CapWritten3563 A P (ρ 1) (ρ 0) (ρ 4) (ρ 2)∧(¬feval E ρ (bitD _ _)∧feval E ρ (bitD _ _)))∨
  (¬feval E ρ (capWrittenD3563 _ _ _ _)∧_))↔_
 simp only [capWrittenExact3563 A P,bitD_internal E H Q,destRunOldT3595,destRunNewT3595,allCellExact3539 A P,Arithmetic.teval,scEq3005 A P,pairPosT3587,pairPos3587]
 by_cases h:CapWritten3563 A P (ρ 1) (ρ 0) (ρ 4) (ρ 2) <;> simp [h] <;> rfl

def DestRunPacket3595(q b n T start W ip code base k:A.α):Prop:=
 (M).bit (stateAtI M q b n T (pairPos3587 A start k) (num M (destRead3595 0))) W∧
 (M).bit (inputAtI M q b n T (pairPos3587 A start k) ip) W∧
 leP A (pairPos3587 A code k) T∧(M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 3) (pairPos3587 A code k)) W∧
 leP A (A.add base k) T∧(M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 4) (A.add base k)) W∧
 (∀j,ltP A j (num M 5)→j≠num M 3→j≠num M 4→∃h,leP A h T∧
   (M).bit (headAtI M q b n T start j h) W∧(M).bit (headAtI M q b n T (pairPos3587 A start k) j h) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→DestRunCell3595 A P q b n T start W base k j p
-- [k,code,base,q,b,n,T,start,W,ip]
def destRunNowT3595:PATerm:=pairPosT3587 (.var 7) (.var 0)
def destRunHeadsD3595:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5))
 (.imp (.neg (.eq (.var 0) (nTerm3101 3))) (.imp (.neg (.eq (.var 0) (nTerm3101 4))) (.ex
  (dand (dle (.var 0) (.var 8))
   (dand (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)))
    (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (pairPosT3587 (.var 9) (.var 2)) (.var 1) (.var 0)))))))))
def destRunCellsD3595:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 8)) destRunCellD3595)))
def destRunD3595:DFormula:=
 dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) destRunNowT3595 (nTerm3101 (destRead3595 0))))
 (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) destRunNowT3595 (.var 9)))
 (dand (dle (pairPosT3587 (.var 1) (.var 0)) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) destRunNowT3595 (nTerm3101 3) (pairPosT3587 (.var 1) (.var 0))))
 (dand (dle (.add (.var 2) (.var 0)) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) destRunNowT3595 (nTerm3101 4) (.add (.var 2) (.var 0))))
 (dand destRunHeadsD3595 destRunCellsD3595))))))
def destRunEnv3595(code base q b n T start W ip:A.α):A.Env:=fun j=>match j with |0=>code|1=>base|2=>q|3=>b|4=>n|5=>T|6=>start|7=>W|_=>ip
include P in
theorem destRunExact3595(q b n T start W ip code base k:A.α):
 feval E (push k (destRunEnv3595 A code base q b n T start W ip)) destRunD3595↔DestRunPacket3595 A P q b n T start W ip code base k:=by
 unfold destRunD3595 DestRunPacket3595
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,destRunNowT3595,pairPosT3587,pairPos3587,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold destRunHeadsD3595
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→feval E _ (.neg (.eq _ _))→∃h,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P,pairPosT3587]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold destRunCellsD3595
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ destRunCellD3595)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,destRunCellExact3595 A P,Arithmetic.teval,nTermEval3101 A P];rfl

def destRunTrim3595:TS:=fun j=>match j with |0=>.var 0|1=>.var 1|2=>.var 2|3=>.var 3|4=>.var 4|5=>.var 5|6=>.var 6|7=>.var 7|8=>.var 8|_=>.var 9
def destRunGuardD3595:DFormula:=.imp (dle (.var 0) (.var 10)) (substF destRunTrim3595 destRunD3595)
def destRunBoundEnv3595(code base q b n T start W ip d:A.α):A.Env:=fun j=>match j with |0=>code|1=>base|2=>q|3=>b|4=>n|5=>T|6=>start|7=>W|8=>ip|_=>d
include P in
theorem destRunGuardExact3595(q b n T start W ip code base d k:A.α):
 feval E (push k (destRunBoundEnv3595 A code base q b n T start W ip d)) destRunGuardD3595↔
 (leP A k d→DestRunPacket3595 A P q b n T start W ip code base k):=by
 unfold destRunGuardD3595
 change (feval E _ (dle _ _)→feval E _ (substF destRunTrim3595 destRunD3595))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (push k (destRunBoundEnv3595 A code base q b n T start W ip d)) destRunTrim3595=push k (destRunEnv3595 A code base q b n T start W ip):=by
   funext j;rcases j with _|_|_|_|_|_|_|_|_|j <;> rfl
 rw [he];exact destRunExact3595 A P q b n T start W ip code base k
#print axioms destRunCellExact3595
#print axioms destRunExact3595
#print axioms destRunGuardExact3595
end ATG.PAResearch.Z3595
