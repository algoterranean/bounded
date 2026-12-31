import BlockElapsed3619
import BlockIndex3619
import StateCheck3579
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta feval push)
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C


-- One genuine nonstandard-coordinate source-state block, including
-- the real selector row, internally long destinations and 36 real rows.
include P in
theorem actualOneBlock3619(raw:List Bool)(a0 w0 w1:Nat)
 (q b e R da dc oa oc p n T start ip W F S k:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hk:ltP A k q)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T
    (blockNow3611 A start k (beta E oa oc (A.mul k (num M 36)))) (num M 229) ip W
    (blockHeads3611 A P H S k (beta E oa oc (A.mul k (num M 36)))) V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hUnary:V (num M 4) (A.succ (A.add S k))=num M 1)
 (hPay:leP A (blockNow3611 A start (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36)))) T)
 (hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (blockNow3611 A start (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36))))
  (num M 229) ip W (blockHeads3611 A P H S (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36)))) V:=by
 let r:=A.mul k (num M 36)
 let c:=beta E oa oc r
 let c':=beta E oa oc (A.mul (A.succ k) (num M 36))
 let HH:=blockHeads3611 A P H S k c
 let t:=blockNow3611 A start k c
 have hRange:∀j,j<36→ltP A (sourceAt3603 A P r j) (A.mul q (num M 36)):=blockIndexRange3619 A P q k hk
 have hElapsed:skipChainPos3587 A P (A.succ t) (sourceDs3603 A P q da dc r) 36=blockNow3611 A start (A.succ k) c':=by
   change skipChainPos3587 A P (A.succ (blockNow3611 A start k (beta E oa oc r))) (sourceDs3603 A P q da dc r) 36=_
   rw [blockElapsed3619 A P q da dc oa oc _ r start k ho hRange]
   change blockNow3611 A start (A.succ k) (beta E oa oc (sourceAt3603 A P (A.mul k (num M 36)) 36))=_
   rw [blockIndexSucc3619 A P]
 have hEnd:leP A (skipChainPos3587 A P (A.succ t) (sourceDs3603 A P q da dc r) 36) T:=by rw [hElapsed];exact hPay
 have hi:ltP A t T:= (succ_le_lt A C _ _).mp
     (le_trans A C _ _ _ (skipChainMono3587 A P _ _ 0 36 (by decide)) hEnd)
 have hne:∀i:Nat,i<3→num M i≠num M 3∧num M i≠num M 4:=by
     intro i hi;constructor <;> intro h <;> have he:=numInj2981 A P h <;> omega
 have hv0':V (num M 0) (HH (num M 0))=num M w0:=by simpa [HH,blockHeads3611,atHead3555,(hne 0 (by decide)).1,(hne 0 (by decide)).2] using hv0
 have hv1':V (num M 1) (HH (num M 1))=num M w1:=by simpa [HH,blockHeads3611,atHead3555,(hne 1 (by decide)).1,(hne 1 (by decide)).2] using hv1
 have hv4':V (num M 4) (HH (num M 4))=num M 1:=by simpa [HH,blockHeads3611,atHead3555] using hUnary
 have hSel:=actualStateCheck3579 A P raw a0 w0 w1 1 n T t ip W F HH V
     hTrace hi hBase ha hw0 hw1 (by decide) hInput hIp hv0' hv1' hv4' hSelect
 have h34:num M 3≠num M 4:=by intro h;have ht:=numInj2981 A P h;omega
 have hp3:HH (num M 3)=A.succ (beta E oa oc r):=by simp [HH,blockHeads3611,atHead3555,h34,c]
 have hSel':Frame3378 A P (num M 2202) (num M 12) n T (A.succ t) (num M (skipId3587 true 36 0)) ip W HH V:=by exact hSel
 have hNext:=actualExpandedSkip3603 A P raw a0 true 36 q b e R da dc oa oc p r n T (A.succ t) ip W F HH V
      ho hb hCode hRows hRange hTrace hSel' ha (by decide) (by decide) hInput hIp hp3 hEnd hSkip
 rw [hElapsed] at hNext
 have hIndex:sourceAt3603 A P r 36=A.mul (A.succ k) (num M 36):=blockIndexSucc3619 A P k
 rw [hIndex] at hNext
 have hHe:atHead3555 A P (atHead3555 A P HH 3 (A.succ c')) 4 (A.succ (HH (num M 4)))=blockHeads3611 A P H S (A.succ k) c':=by
     funext j
     by_cases hj:j=num M 4
     · subst j;simp [HH,blockHeads3611,atHead3555,(C).addS]
     · by_cases hj3:j=num M 3 <;> simp [HH,blockHeads3611,atHead3555,hj,hj3,h34]
 change Frame3378 A P (num M 2202) (num M 12) n T (blockNow3611 A start (A.succ k) c') (num M 229) ip W
   (atHead3555 A P (atHead3555 A P HH 3 (A.succ c')) 4 (A.succ (HH (num M 4)))) V at hNext
 rw [hHe] at hNext
 exact hNext
#print axioms actualOneBlock3619
end ATG.PAResearch.Z3619
