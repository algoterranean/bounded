import MacroGeometry3635
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1900000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Actual START to exact selected source row, through the real paid clock
-- tick, internally long state-block loop, and input/work target selector.
include P in
theorem actualClockTarget3635(raw:List Bool)(a0 w0 w1:Nat)
 (q b e R da dc oa oc p n T start ip W F x consumed N:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hN:ltP A N q)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hip:leP A ip (sc M n))
 (hH3:H (num M 3)=A.zero)(hH4:H (num M 4)=A.succ (A.add x consumed))
 (hSep:V (num M 4) (A.succ (A.add x consumed))=num M 2)(hMarker:V (num M 3) A.zero=num M 2)
 (hLive:V (num M 4) x=num M 1)
 (hZero:∀h,ltP A x h→leP A h (A.add x consumed)→V (num M 4) h=num M 0)
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hUnary:∀h,ltP A (A.succ (A.add x consumed)) h→leP A h (A.add (A.succ (A.add x consumed)) N)→V (num M 4) h=num M 1)
 (hTail:∀h,ltP A (A.add (A.succ (A.add x consumed)) N) h→V (num M 4) h=A.zero)
 (hPay:leP A (selectTime3635 A start consumed N (beta E oa oc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)))) T)
 (hClock:OClockRows3579 raw)(hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T
 (selectTime3635 A start consumed N (beta E oa oc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)))) (num M selectedTag3579) ip W
 (targetHeads3635 A P H (A.succ (A.add x consumed)) N (beta E oa oc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1))))
 (spentClockV3579 A P V x):=by
 let S:=A.succ (A.add x consumed)
 let r:=A.mul N (num M 36)
 let j:=targetIndex3579 a0 w0 w1
 let c:=beta E oa oc r
 let c':=beta E oa oc (sourceAt3603 A P r j)
 let t:=blockNow3611 A (tickTime3579 A start consumed) N c
 let HH:=blockHeads3611 A P H S N c
 let VV:=spentClockV3579 A P V x
 have hj:j≤35:=by unfold j targetIndex3579;omega
 have htime:skipChainPos3587 A P (A.succ t) (sourceDs3603 A P q da dc r) j=selectTime3635 A start consumed N c':=
   targetElapsed3635 A P q da dc oa oc N start consumed j ho hN hj
 have hPaid:leP A (skipChainPos3587 A P (A.succ t) (sourceDs3603 A P q da dc r) j) T:=by rw [htime];exact hPay
 have ht:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C t))
   (le_trans A C _ _ _ (skipChainMono3587 A P _ _ 0 j (by omega)) hPaid)
 have hRun:∀k,ltP A k N→V (num M 4) (A.succ (A.add S k))=num M 1:=by
   intro k hk
   apply hUnary
   · exact le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _)
   · rw [←(C).addS];exact add_mono_left A C _ _ S ((succ_le_lt A C _ _).mpr hk)
 have hf:=actualClockBlock3619 A P raw a0 w0 w1 q b e R da dc oa oc p n T start ip W F x consumed N H V
   ho hb hCode hRows (lt_le A _ _ hN) hTrace hBase ha hw0 hw1 hInput hip hH3 hH4 hSep hMarker hLive hZero hv0 hv1 hRun ht hClock hSelect hSkip
 have hH:HH (num M 3)=A.succ c:=targetHeadsCode3635 A P H S N c
 have hv0':VV (num M 0) (HH (num M 0))=num M w0:=by
   rw [show HH (num M 0)=H (num M 0) from targetHeadsLow3635 A P H S N c 0 (by decide)]
   exact (spentLow3635 A P V x _ 0 (by decide)).trans hv0
 have hv1':VV (num M 1) (HH (num M 1))=num M w1:=by
   rw [show HH (num M 1)=H (num M 1) from targetHeadsLow3635 A P H S N c 1 (by decide)]
   exact (spentLow3635 A P V x _ 1 (by decide)).trans hv1
 have ht0:VV (num M 4) (HH (num M 4))=num M 0:=by
   rw [show HH (num M 4)=A.succ (A.add S N) from targetHeadsState3635 A P H S N c]
   have hx:ltP A x (A.succ (A.add S N)):=lt_le_trans A C _ _ _
     (le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
   change spentClockV3579 A P V x (num M 4) (A.succ (A.add S N))=num M 0
   rw [spentAbove3635 A P V x _ hx,hTail _ (lt_self_succ A C _)]
   rfl
 have hg:=actualTargetSelect3619 A P raw a0 w0 w1 q b e R da dc oa oc p n T t ip W F N HH VV
   ho hb (expandedSpent3635 A P V x _ p hCode) hRows hN hTrace hf ha hw0 hw1 hInput hip hH hv0' hv1' ht0 hPaid hSelect hSkip
 rw [htime] at hg
 exact (targetHeadsReplace3635 A P H S N c c') ▸ hg
#print axioms actualClockTarget3635
end ATG.PAResearch.Z3635
