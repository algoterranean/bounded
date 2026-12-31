import LaneStep3555
import ReverseSyntax3547
namespace ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547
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

def Wiped3555(j p k:A.α):Prop:=j=A.zero∧ltP A A.zero p∧leP A p k
def wipedD3555(j p k:PATerm):DFormula:=
 dand (.eq j .zero) (dand (dlt .zero p) (dle p k))
include P in
theorem wipedExact3555(ρ:A.Env)(j p k:PATerm):
 feval E ρ (wipedD3555 j p k)↔Wiped3555 A (teval E ρ j) (teval E ρ p) (teval E ρ k):=by
 unfold wipedD3555 Wiped3555
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H];rfl

def WipeCell3555(q b n T start W k j p:A.α):Prop:=
 if Wiped3555 A j p k then
   ¬(M).bit (cellAtI M q b n T (A.add start k) j p) W∧
   ¬(M).bit (sc M (cellAtI M q b n T (A.add start k) j p)) W
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [p,j,k,q,b,n,T,start,W], same tape coordinates as EchoSyntax3539
def wipeCellD3555:DFormula:=
 dor (dand (wipedD3555 (.var 1) (.var 0) (.var 2))
      (dand (.neg (bitD (.var 8) echoCurrentCellT3539)) (.neg (bitD (.var 8) (.succ echoCurrentCellT3539)))))
 (dand (.neg (wipedD3555 (.var 1) (.var 0) (.var 2)))
   (pairEchoD3547 (.var 8) echoOriginCellT3539 echoCurrentCellT3539))
include P in
theorem wipeCellExact3555(ρ:A.Env):
 feval E ρ wipeCellD3555↔WipeCell3555 A P (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 2) (ρ 1) (ρ 0):=by
 unfold wipeCellD3555 WipeCell3555
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,wipedExact3555 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((Wiped3555 A (ρ 1) (ρ 0) (ρ 2)∧(¬feval E ρ (bitD _ _)∧¬feval E ρ (bitD _ _)))∨
   (¬feval E ρ (wipedD3555 _ _ _)∧_))↔_
 simp only [wipedExact3555 A P,bitD_internal E H Q,echoOriginCellT3539,echoCurrentCellT3539,allCellExact3539 A P,Arithmetic.teval,scEq3005 A P]
 by_cases h:Wiped3555 A (ρ 1) (ρ 0) (ρ 2) <;> simp [h] <;> rfl

-- Actual state90 at row start+k; source/counter head1+k; all other
-- work heads and every not-yet-erased cell echo the initial actual row.
def WipePacket3555(q b n T start W k:A.α):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) (num M wipeData3555)) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) A.zero (A.succ k)) W∧
 (∀j,ltP A j (num M 5)→j≠A.zero→∃h,leP A h T∧
   (M).bit (headAtI M q b n T start j h) W∧(M).bit (headAtI M q b n T (A.add start k) j h) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→WipeCell3555 A P q b n T start W k j p
def wipeNowT3555:PATerm:=.add (.var 5) (.var 0)
-- free [k,q,b,n,T,start,W]. Other heads bind j,h.
def wipeHeadsD3555:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5)) (.imp (.neg (.eq (.var 0) .zero)) (.ex
 (dand (dle (.var 0) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) (.var 0)))
 (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 2)) (.var 1) (.var 0))))))))
def wipeCellsD3555:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 6)) wipeCellD3555)))
def wipePacketD3555:DFormula:=
 dand (bitD (.var 6) (stateT3346 (.var 1) (.var 2) (.var 3) (.var 4) wipeNowT3555 (nTerm3101 wipeData3555)))
 (dand (bitD (.var 6) (inputT3386 (.var 1) (.var 2) (.var 3) (.var 4) wipeNowT3555 .zero))
 (dand (dle (.succ (.var 0)) (.var 4))
 (dand (bitD (.var 6) (allHeadT3539 (.var 1) (.var 2) (.var 3) (.var 4) wipeNowT3555 .zero (.succ (.var 0))))
 (dand wipeHeadsD3555 wipeCellsD3555))))
def wipeEnv3555(q b n T start W:A.α):A.Env:=fun j=>match j with |0=>q|1=>b|2=>n|3=>T|4=>start|_=>W
include P in
theorem wipePacketExact3555(q b n T start W k:A.α):
 feval E (push k (wipeEnv3555 A q b n T start W)) wipePacketD3555↔WipePacket3555 A P q b n T start W k:=by
 unfold wipePacketD3555 WipePacket3555
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,wipeNowT3555,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold wipeHeadsD3555
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃h,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   rfl
 · unfold wipeCellsD3555
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ wipeCellD3555)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,wipeCellExact3555 A P,Arithmetic.teval,nTermEval3101 A P];rfl

def wipeTrimMap3555:TS:=fun j=>match j with |0=>.var 0|1=>.var 1|2=>.var 2|3=>.var 3|4=>.var 4|5=>.var 5|_=>.var 6
def wipeGuardD3555:DFormula:=.imp (dle (.var 0) (.var 7)) (substF wipeTrimMap3555 wipePacketD3555)
def wipeBoundEnv3555(q b n T start W N:A.α):A.Env:=fun j=>match j with |0=>q|1=>b|2=>n|3=>T|4=>start|5=>W|_=>N
include P in
theorem wipeGuardExact3555(q b n T start W N k:A.α):
 feval E (push k (wipeBoundEnv3555 A q b n T start W N)) wipeGuardD3555↔
 (leP A k N→WipePacket3555 A P q b n T start W k):=by
 unfold wipeGuardD3555
 change (feval E _ (dle _ _)→feval E _ (substF wipeTrimMap3555 wipePacketD3555))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (push k (wipeBoundEnv3555 A q b n T start W N)) wipeTrimMap3555=push k (wipeEnv3555 A q b n T start W):=by
   funext j;rcases j with _|_|_|_|_|_|j <;> rfl
 rw [he];exact wipePacketExact3555 A P q b n T start W k
#print axioms wipedExact3555
#print axioms wipeCellExact3555
#print axioms wipePacketExact3555
#print axioms wipeGuardExact3555
end ATG.PAResearch.Z3555
