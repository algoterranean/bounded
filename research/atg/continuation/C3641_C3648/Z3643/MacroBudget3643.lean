import LiveMacro3635
import RoundBudget3535
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3579 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3635
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1400000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

noncomputable def macroCost3643(q L cap:A.α):A.α:=
 rewindTime3635 A (selectedRowTime3603 A P (selectTime3635 A A.zero cap q L) q q) L
include P in
theorem selectTimeExact3643(start consumed N c:A.α):
 selectTime3635 A start consumed N c=A.add start (selectTime3635 A A.zero consumed N c):=by
 unfold selectTime3635 blockNow3611
 rw [tickTimeExact3579 A P,tickTimeExact3579 A P,zero_add A C,add_assoc A C,add_assoc A C,(C).addS]
 simp only [add_assoc A C]
include P in
theorem macroCostTranslate3643(start q L cap N d off off':A.α):
 rewindTime3635 A (selectedRowTime3603 A P (selectTime3635 A start cap N off) N d) off'=
 A.add start (rewindTime3635 A (selectedRowTime3603 A P (selectTime3635 A A.zero cap N off) N d) off'):=by
 rw [selectTimeExact3643 A P start,selectedRowTimeExact3603 A P,selectedRowTimeExact3603 A P]
 unfold rewindTime3635
 simp only [add_assoc A C,(C).addS,succ_add A C]
include P in
theorem macroCostMono3643(q L cap N d off off' k:A.α)
 (hN:leP A N q)(hd:leP A d q)(hc:leP A k cap)(ho:leP A off L)(ho':leP A off' L):
 leP A (rewindTime3635 A (selectedRowTime3603 A P (selectTime3635 A A.zero k N off) N d) off')
  (macroCost3643 A P q L cap):=by
 have hadd(a b c d:A.α)(ha:leP A a b)(hb:leP A c d):leP A (A.add a c) (A.add b d):=add_mono₂ A P _ _ _ _ ha hb
 have hs(a b:A.α)(h:leP A a b):leP A (A.succ a) (A.succ b):=by
   obtain ⟨d,he⟩:=h
   exact ⟨d,by rw [succ_add A C,he]⟩
 unfold macroCost3643 rewindTime3635
 apply hs
 apply hadd _ _ _ _ _ ho'
 apply hs
 rw [selectedRowTimeExact3603 A P,selectedRowTimeExact3603 A P]
 apply hadd
 · unfold selectTime3635 blockNow3611
   apply hs
   apply hadd _ _ _ _ _ ho
   apply hadd _ _ _ _ _ hN
   rw [tickTimeExact3579 A P,tickTimeExact3579 A P]
   exact hadd _ _ _ _ (le_refl A C _) (hadd _ _ _ _ (hadd _ _ _ _ hc hc) (le_refl A C _))
 · exact hadd _ _ _ _ hN (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ hd hd) hd) (le_refl A C _))
include P in
theorem actualMacroBound3643(q da dc oa oc start consumed N cap:A.α)(a0 w0 w1:Nat)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hN:ltP A N q)(hc:leP A consumed cap)(ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2):
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let L:=beta E oa oc (A.mul q (num M 36))
 leP A (rewindTime3635 A (macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1) (beta E oa oc (A.succ r)))
 (A.add start (macroCost3643 A P q L cap)):=by
 dsimp only
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let L:=beta E oa oc (A.mul q (num M 36))
 have hr:ltP A r (A.mul q (num M 36)):=blockIndexRange3619 A P q N hN _ (by unfold targetIndex3579;omega)
 have hoff:leP A (beta E oa oc r) L:=offsetsMono3531 A P _ da dc q oa oc ho _ _ (lt_le A _ _ hr) (le_refl A C _)
 have hoff':leP A (beta E oa oc (A.succ r)) L:=offsetsMono3531 A P _ da dc q oa oc ho _ _ ((succ_le_lt A C _ _).mpr hr) (le_refl A C _)
 have hd:leP A d q:=by
   unfold d unaryDest3531
   split
   · exact lt_le A _ _ ‹ltP A z q›
   · exact zero_le A C _
 change leP A (rewindTime3635 A (selectedRowTime3603 A P (selectTime3635 A start consumed N (beta E oa oc r)) N d) (beta E oa oc (A.succ r))) _
 rw [macroCostTranslate3643 A P start q L consumed N d (beta E oa oc r) (beta E oa oc (A.succ r))]
 exact add_mono_left A C _ _ start (macroCostMono3643 A P q L cap N d _ _ consumed (lt_le A _ _ hN) hd hc hoff hoff')
#print axioms selectTimeExact3643
#print axioms macroCostTranslate3643
#print axioms macroCostMono3643
#print axioms actualMacroBound3643
end ATG.PAResearch.Z3643
