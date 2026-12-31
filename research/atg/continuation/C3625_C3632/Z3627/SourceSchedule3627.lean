import ActionSchedule3627
import SourceSelect3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3619 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem sourceOutHeadMove3627(q b e r old new:A.α)
 (hMove:(sourceAct3627 A P q b e r 5=0∧new=old)∨(0<sourceAct3627 A P q b e r 5∧new=sc M old)):
 moveI M (A.succ old) (A.succ new) (num M (if 0<sourceAct3627 A P q b e r 5 then 2 else 1)):=by
 rcases hMove with ⟨h0,he⟩|⟨hpos,he⟩
 · rw [he,h0];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 · rw [if_pos hpos,he];exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P,scEq3005 A P]⟩)

-- All six actual motion prerequisites plus exact source next-row fields.
-- Importantly the schedule is calculated from the historical source
-- motion witnesses, not from a presumed future physical interpreter row.
include P in
theorem actualSourceSchedule3627(q b n T i r e W F R ip old base S:A.α)
 (H:A.α→A.α)(a0:Nat)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36)))
 (hShape:sShape M q b n T i W)(hFrame:∀j,ltP A j (num M 2)→leP A (H j) T∧(M).bit (sHeadAt M q b n T i j (H j)) W)
 (hOld:leP A old T)(hOldBit:(M).bit (sOutLen M q b n T i old) W)
 (hHead:H (num M 2)=A.succ old)
 (ha:a0≤3)(hip:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a0) F)
 (hNext:sNextInput M q b n T i r ip e W)(hWork:sNextWork M q b n T i r e W)(hOut:sNextOut M q b n T i r e W):
 ∃ip' new0 new1 newO:A.α,∃a':Nat,
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ newO)
 let pp:=inputSchedule3627 A ip ip'
 let aa:=scanSchedule3627 a0 a'
 let val:=sourceAct3627 A P q b e r
 (∀j,j<6→aa j≤3∧inputSymbolI M n (pp j) (num M (aa j)) F∧leP A (pp j) (sc M n))∧
 (∀j,j<6→inputMoveI M (pp j) (pp (j+1)) (num M (actIM3595 j (val j))) (sc M n))∧
 (∀j,j<6→∀k,k<5→moveI M (atHead3555 A P (HH j) 3 (A.succ (pairPos3587 A base (num M j))) (num M k))
   (HH (j+1) (num M k)) (num M (actMv3595 j (val j) k)))∧
 leP A ip' (sc M n)∧(M).bit (sInputAt M q b n T (sc M i) ip') W∧
 leP A new0 T∧(M).bit (sHeadAt M q b n T (sc M i) (num M 0) new0) W∧
 leP A new1 T∧(M).bit (sHeadAt M q b n T (sc M i) (num M 1) new1) W∧
 sWorkUpdate M q b n T i (num M 0) (H (num M 0)) (num M (val 0)) W∧
 sWorkUpdate M q b n T i (num M 1) (H (num M 1)) (num M (val 1)) W∧
 leP A newO T∧(M).bit (sOutLen M q b n T (sc M i) newO) W∧
 ((val 5=0∧newO=old)∨(0<val 5∧newO=sc M old∧((M).bit (sOutBit M q b n T (sc M i) old) W↔val 5=2)))∧
 (∀j,leP A j T→ltI M j old→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W)):=by
 obtain ⟨ip',a',hip',hIpBit,hm,ha',hA'⟩:=sourceInputMotion3627 A P q b n T i r e W F R ip hRows hr hNext
 obtain ⟨an,han,he⟩:=finiteIndex2973 A P a' 3 ha'
 subst a'
 have h0:=hFrame (num M 0) (numLt3362 A P 0 2 (by decide))
 have h1:=hFrame (num M 1) (numLt3362 A P 1 2 (by decide))
 obtain ⟨new0,hn0,hb0,hm0,hu0⟩:=sourceWorkMotion3627 A P q b n T i r e W R (H (num M 0)) 0 hRows hr hShape (by decide) h0.1 h0.2 hWork
 obtain ⟨new1,hn1,hb1,hm1,hu1⟩:=sourceWorkMotion3627 A P q b n T i r e W R (H (num M 1)) 1 hRows hr hShape (by decide) h1.1 h1.2 hWork
 obtain ⟨newO,hnO,hbO,hmO,hpre⟩:=sourceOutMotion3627 A P q b n T i r e W R old hRows hr hShape.2.2.2 hOld hOldBit hOut
 have ho:moveI M (H (num M 2)) (A.succ newO) (num M (if 0<sourceAct3627 A P q b e r 5 then 2 else 1)):=by
   rw [hHead];apply sourceOutHeadMove3627 A P q b e r old newO
   exact hmO.elim Or.inl (fun h=>Or.inr ⟨h.1,h.2.1⟩)
 refine ⟨ip',new0,new1,newO,an,?_,?_,?_,hip',hIpBit,hn0,hb0,hn1,hb1,hu0,hu1,hnO,hbO,hmO,hpre⟩
 · exact inputScheduleScans3627 A P ip ip' n F a0 an ha han hip hip' hInput hA'
 · exact inputScheduleMoves3627 A P ip ip' n (sourceAct3627 A P q b e r) hm
 · exact actHeadsMoves3627 A P H base S new0 new1 (A.succ newO) (sourceAct3627 A P q b e r) hm0 hm1 ho
#print axioms sourceOutHeadMove3627
#print axioms actualSourceSchedule3627
end ATG.PAResearch.Z3627
