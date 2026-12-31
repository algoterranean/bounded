import TokenPair3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3571 ATG.PAResearch.Z3579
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

def pairPos3587(base k:A.α):A.α:=A.add base (A.add k k)
def pairPosT3587(base k:PATerm):PATerm:=.add base (.add k k)
include P in
theorem pairPosZero3587(base:A.α):pairPos3587 A base A.zero=base:=by simp [pairPos3587,(C).add0]
include P in
theorem pairPosSucc3587(base k:A.α):pairPos3587 A base (A.succ k)=A.succ (A.succ (pairPos3587 A base k)):=by
 simp [pairPos3587,succ_add A C,(C).addS]
include P in
theorem pairPosLe3587(base k j:A.α)(h:leP A k j):leP A (pairPos3587 A base k) (pairPos3587 A base j):=by
 unfold pairPos3587
 apply add_mono_left A C
 apply le_trans A C _ (A.add k j) _
 · exact add_mono_left A C _ _ k h
 · rw [add_comm A C k j];exact add_mono_left A C _ _ j h

def TokenRun3587(q b n T start W s ip base k:A.α):Prop:=
 (M).bit (stateAtI M q b n T (pairPos3587 A start k) s) W∧
 (M).bit (inputAtI M q b n T (pairPos3587 A start k) ip) W∧
 leP A (pairPos3587 A base k) T∧
 (M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 3) (pairPos3587 A base k)) W∧
 (∀j,ltP A j (num M 5)→j≠num M 3→∃u,leP A u T∧
   (M).bit (headAtI M q b n T start j u) W∧(M).bit (headAtI M q b n T (pairPos3587 A start k) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (pairPos3587 A start k) j p)
-- [k,base,N,q,b,n,T,start,W,state,ip]
def tokenRunHeadsD3587:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5)) (.imp (.neg (.eq (.var 0) (nTerm3101 3))) (.ex
 (dand (dle (.var 0) (.var 8))
 (dand (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)))
        (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (pairPosT3587 (.var 9) (.var 2)) (.var 1) (.var 0))))))))
def tokenRunCellsD3587:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 8))
 (pairEchoD3547 (.var 10)
   (allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0))
   (allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (pairPosT3587 (.var 9) (.var 2)) (.var 1) (.var 0))))))
def tokenRunNowT3587:PATerm:=pairPosT3587 (.var 7) (.var 0)
def tokenRunD3587:DFormula:=
 dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) tokenRunNowT3587 (.var 9)))
 (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) tokenRunNowT3587 (.var 10)))
 (dand (dle (pairPosT3587 (.var 1) (.var 0)) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) tokenRunNowT3587 (nTerm3101 3) (pairPosT3587 (.var 1) (.var 0))))
 (dand tokenRunHeadsD3587 tokenRunCellsD3587))))
def tokenRunEnv3587(base N q b n T start W s ip:A.α):A.Env:=fun j=>match j with |0=>base|1=>N|2=>q|3=>b|4=>n|5=>T|6=>start|7=>W|8=>s|_=>ip

include P in
theorem tokenRunExact3587(q b n T start W s ip base N k:A.α):
 feval E (push k (tokenRunEnv3587 A base N q b n T start W s ip)) tokenRunD3587↔
 TokenRun3587 A P q b n T start W s ip base k:=by
 unfold tokenRunD3587 TokenRun3587
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,tokenRunNowT3587,pairPosT3587,pairPos3587,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold tokenRunHeadsD3587
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃u,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P,pairPosT3587];rfl
 · unfold tokenRunCellsD3587
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (pairEchoD3547 _ _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,pairEchoExact3547 A P,allCellExact3539 A P,Arithmetic.teval,nTermEval3101 A P,pairPosT3587];rfl
def tokenRunGuardD3587:DFormula:=.imp (dle (.var 0) (.var 2)) tokenRunD3587
include P in
theorem tokenRunGuardExact3587(q b n T start W s ip base N k:A.α):
 feval E (push k (tokenRunEnv3587 A base N q b n T start W s ip)) tokenRunGuardD3587↔
 (leP A k N→TokenRun3587 A P q b n T start W s ip base k):=by
 unfold tokenRunGuardD3587
 change (feval E _ (dle _ _)→feval E _ tokenRunD3587)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _;exact tokenRunExact3587 A P q b n T start W s ip base N k
#print axioms pairPosZero3587
#print axioms pairPosSucc3587
#print axioms pairPosLe3587
#print axioms tokenRunExact3587
#print axioms tokenRunGuardExact3587
end ATG.PAResearch.Z3587
