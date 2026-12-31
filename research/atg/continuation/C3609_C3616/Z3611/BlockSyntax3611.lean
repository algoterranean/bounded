import LaneIP3579
open ATG.PAResearch.Z3579
namespace ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3571
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval beta)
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


-- [c,k,N,q,b,n,T,start,W,ip,oa,oc,S]. c is the true offset.
def blockNowT3611:PATerm:=.add (.add (.var 7) (.var 1)) (.var 0)
def blockHeadT3611:PATerm:=.succ (.add (.var 12) (.var 1))
def blockOtherD3611:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5))
 (.imp (.neg (.eq (.var 0) (nTerm3101 3))) (.imp (.neg (.eq (.var 0) (nTerm3101 4))) (.ex
 (dand (dle (.var 0) (.var 8))
 (dand (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)))
 (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8)
    (.add (.add (.var 9) (.var 3)) (.var 2)) (.var 1) (.var 0)))))))))
def blockCellsD3611:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 8))
 (pairEchoD3547 (.var 10)
 (allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0))
 (allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.add (.add (.var 9) (.var 3)) (.var 2)) (.var 1) (.var 0))))))
def blockPacketD3611:DFormula:=
 dand (dbeta (.var 10) (.var 11) (.mul (.var 1) (nTerm3101 36)) (.var 0))
 (dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) blockNowT3611 (nTerm3101 229)))
 (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) blockNowT3611 (.var 9)))
 (dand (dle (.succ (.var 0)) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) blockNowT3611 (nTerm3101 3) (.succ (.var 0))))
 (dand (dle blockHeadT3611 (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) blockNowT3611 (nTerm3101 4) blockHeadT3611))
 (dand blockOtherD3611 blockCellsD3611)))))))
def blockEnv3611(N q b n T start W ip oa oc S:A.α):A.Env:=fun j=>match j with
 |0=>N|1=>q|2=>b|3=>n|4=>T|5=>start|6=>W|7=>ip|8=>oa|9=>oc|_=>S
def blockNow3611(start k c:A.α):A.α:=A.add (A.add start k) c
def BlockPacket3611(q b n T start W ip oa oc S k c:A.α):Prop:=
 c=beta E oa oc (A.mul k (num M 36))∧
 (M).bit (stateAtI M q b n T (blockNow3611 A start k c) (num M 229)) W∧
 (M).bit (inputAtI M q b n T (blockNow3611 A start k c) ip) W∧
 leP A (A.succ c) T∧
 (M).bit (headAtI M q b n T (blockNow3611 A start k c) (num M 3) (A.succ c)) W∧
 leP A (A.succ (A.add S k)) T∧
 (M).bit (headAtI M q b n T (blockNow3611 A start k c) (num M 4) (A.succ (A.add S k))) W∧
 (∀j,ltP A j (num M 5)→j≠num M 3→j≠num M 4→∃u,leP A u T∧
   (M).bit (headAtI M q b n T start j u) W∧(M).bit (headAtI M q b n T (blockNow3611 A start k c) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (blockNow3611 A start k c) j p)
include P in
theorem blockPacketExact3611(N q b n T start W ip oa oc S k c:A.α):
 feval E (push c (push k (blockEnv3611 A N q b n T start W ip oa oc S))) blockPacketD3611↔
 BlockPacket3611 A P q b n T start W ip oa oc S k c:=by
 unfold blockPacketD3611 BlockPacket3611
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,blockNowT3611,blockHeadT3611,blockNow3611,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr
 · rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold blockOtherD3611
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→feval E _ (.neg (.eq _ _))→∃u,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold blockCellsD3611
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (pairEchoD3547 _ _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,pairEchoExact3547 A P,allCellExact3539 A P,Arithmetic.teval,nTermEval3101 A P];rfl
def blockGuardD3611:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex blockPacketD3611)
include P in
theorem blockGuardExact3611(N q b n T start W ip oa oc S k:A.α):
 feval E (push k (blockEnv3611 A N q b n T start W ip oa oc S)) blockGuardD3611↔
 (leP A k N→∃c,BlockPacket3611 A P q b n T start W ip oa oc S k c):=by
 unfold blockGuardD3611
 change (feval E _ (dle _ _)→∃c,feval E _ blockPacketD3611)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 apply exists_congr;intro c;exact blockPacketExact3611 A P N q b n T start W ip oa oc S k c
#print axioms blockPacketExact3611
#print axioms blockGuardExact3611
end ATG.PAResearch.Z3611
