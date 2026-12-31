import BlockIndex3619
import StateCheck3579
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2500000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem actualTargetSelect3619(raw:List Bool)(a0 w0 w1:Nat)
 (q b e R da dc oa oc p n T start ip W F k:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hk:ltP A k q)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M 229) ip W H V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H (num M 3)=A.succ (beta E oa oc (A.mul k (num M 36))))
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hZero:V (num M 4) (H (num M 4))=num M 0)
 (hPay:leP A (skipChainPos3587 A P (A.succ start) (sourceDs3603 A P q da dc (A.mul k (num M 36))) (targetIndex3579 a0 w0 w1)) T)
 (hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T
  (skipChainPos3587 A P (A.succ start) (sourceDs3603 A P q da dc (A.mul k (num M 36))) (targetIndex3579 a0 w0 w1))
  (num M selectedTag3579) ip W
  (atHead3555 A P H 3 (A.succ (beta E oa oc (sourceAt3603 A P (A.mul k (num M 36)) (targetIndex3579 a0 w0 w1))))) V:=by
 let j:=targetIndex3579 a0 w0 w1
 let r:=A.mul k (num M 36)
 have hj:j≤35:=by unfold j targetIndex3579;omega
 have hi:ltP A start T:=(succ_le_lt A C _ _).mp (le_trans A C _ _ _ (skipChainMono3587 A P _ _ 0 j (by omega)) hPay)
 have hSel:=actualStateCheck3579 A P raw a0 w0 w1 0 n T start ip W F H V
    hTrace hi hBase ha hw0 hw1 (by decide) hInput hIp hv0 hv1 hZero hSelect
 by_cases hz:j=0
 · change Frame3378 A P (num M 2202) (num M 12) n T (skipChainPos3587 A P (A.succ start) (sourceDs3603 A P q da dc r) j) _ _ _ (atHead3555 A P H 3 (A.succ (beta E oa oc (sourceAt3603 A P r j)))) V
   rw [hz,sourceAtZero3603 A P,←hH,pairHeadNoop3587 A P]
   change Frame3378 A P (num M 2202) (num M 12) n T (A.succ start) (num M selectedTag3579) ip W H V
   have hh:selectorState3579 a0 w0 w1 0=selectedTag3579:=by simp [selectorState3579,targetState3579,show targetIndex3579 a0 w0 w1=0 from hz,selectedTag3579]
   rw [hh] at hSel;exact hSel
 · have hh:selectorState3579 a0 w0 w1 0=skipId3587 false j 0:=by
     simp [selectorState3579,targetState3579,show targetIndex3579 a0 w0 w1=j from rfl,hz,skipId3587,targetId3587]
   rw [hh] at hSel
   have hNext:=actualExpandedSkip3603 A P raw a0 false j q b e R da dc oa oc p r n T (A.succ start) ip W F H V
     ho hb hCode hRows (fun i hi=>blockIndexRange3619 A P q k hk i (by omega)) hTrace hSel ha (by omega) hj hInput hIp hH hPay hSkip
   let p':=A.succ (beta E oa oc (sourceAt3603 A P r j))
   have h43:num M 4≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
   have hEq:atHead3555 A P (atHead3555 A P H 3 p') 4 (H (num M 4))=atHead3555 A P H 3 p':=by
     have h:atHead3555 A P H 3 p' (num M 4)=H (num M 4):=by simp [atHead3555,h43]
     rw [←h,pairHeadNoop3587 A P]
   change Frame3378 A P (num M 2202) (num M 12) n T (skipChainPos3587 A P (A.succ start) (sourceDs3603 A P q da dc r) j)
     (num M selectedTag3579) ip W (atHead3555 A P (atHead3555 A P H 3 p') 4 (H (num M 4))) V at hNext
   rw [hEq] at hNext
   exact hNext
#print axioms actualTargetSelect3619
end ATG.PAResearch.Z3619
