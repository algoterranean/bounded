import SourceMotion3627
import TargetSelect3619
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3579 ATG.PAResearch.Z3603 ATG.PAResearch.Z3619 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1500000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem sourceScanIndex3627(s:A.α)(a u v:Nat):
 sScanRow M s (num M a) (num M u) (num M v)=sourceAt3603 A P (A.mul s (num M 36)) (targetIndex3579 a u v):=by
 unfold sScanRow sourceAt3603 targetIndex3579
 change A.add (A.mul s (num M 36)) (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (num M a)) (num M u))) (num M v))=_
 rw [←numMul2981 A P,←numAdd2973 A P,←numMul2981 A P,←numAdd2973 A P]
 have he:3*(3*a+u)+v=9*a+3*u+v:=by omega
 rw [he]

include P in
theorem sourceNextFields3627(q b n T row state ip e W F:A.α)(a u v:Nat)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:ltP A state q)(hShape:sShape M q b n T row W)
 (hStep:sStep M q b n T row e W F)
 (hFrame:SFrame A P q b n T row state ip W H V)
 (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
 (hSc0:V (num M 0) (H (num M 0))=num M u)
 (hSc1:V (num M 1) (H (num M 1))=num M v):
 let r:=sourceAt3603 A P (A.mul state (num M 36)) (targetIndex3579 a u v)
 sNextState M q b n T row r e W∧sNextInput M q b n T row r ip e W∧
 sNextWork M q b n T row r e W∧sNextOut M q b n T row r e W:=by
 have h:=searchSelected A P q b n T row state ip (num M a) (num M u) (num M v) e W F H V hs hShape hStep hFrame hIp hInput hSc0 hSc1
 dsimp only at h ⊢
 rw [sourceScanIndex3627 A P] at h;exact h

include P in
theorem sourceDestFromTable3627(q b n T row r e W R da dc:A.α)
 (hR:RankLocal3229 A P q b W)(hStatic:RankLocal3229 A P q b R)
 (hD:SearchDest3523 A P q b e R r (beta E da dc r))
 (hNext:sNextState M q b n T row r e W):
 (M).bit (sStateAt M q b n T (sc M row) (beta E da dc r)) W:=by
 have hcopy:=rankCopies3237 A P R W q b (beta E da dc r) hStatic hR hD.1
 apply sDestination A P q b n T row r e W (beta E da dc r) hR hD.1 hNext
 intro j hj
 exact (hD.2 j hj).trans (hcopy j hj)
#print axioms sourceScanIndex3627
#print axioms sourceNextFields3627
#print axioms sourceDestFromTable3627
end ATG.PAResearch.Z3627
