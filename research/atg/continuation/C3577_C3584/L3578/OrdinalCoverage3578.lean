import FirstCandidate3570
import FirstExitSemantic3538
import GrowthEnvelope3538



namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3514 ATG.PAResearch.L3490
open ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3434 ATG.PAResearch.L3506 ATG.PAResearch.L3426 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

include P in
theorem orderedExitSemantic3570(raw:List Bool)(q b:Nat)(states:List Nat)
 (n T start r W F fh ch w width total remain:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A r T)(hOrder:leP A start r)
 (hf:leP A fh T)(hc:leP A ch T)(hw:leP A (sc M width) T)(hp:leP A (sc M total) T)(hm:leP A (sc M n) T)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hExit:StateIn3514 A P (num M q) (num M b) n T r W [22,q])
 (hEarlier:∀t,leP A start t→ltP A t r→¬StateIn3514 A P (num M q) (num M b) n T t W [22,q])
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 3) width) W)
 (hCapHead:(M).bit (headAtI M (num M q) (num M b) n T start (num M 4) (sc M total)) W)
 (hCandidate:WitnessTape3434 A P (num M q) (num M b) n T start W w width)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T start n W)
 (hCap:CapTape3522 A P (num M q) (num M b) n T start W total remain)
 (hCert:TestQuietCert3538 raw q b states):
 FlagZero3530 A P (num M q) (num M b) n T r W fh∧
 WitnessTape3434 A P (num M q) (num M b) n T r W w width∧
 BlankTail3514 A P (num M q) (num M b) n T r W width∧
 (M).bit (headAtI M (num M q) (num M b) n T r (num M 3) width) W∧
 Measured3394 A P (num M q) (num M b) n T r n W∧
 (M).bit (headAtI M (num M q) (num M b) n T r (num M 4) (sc M total)) W∧
 CapTape3522 A P (num M q) (num M b) n T r W total remain:=by
 obtain ⟨L,hEq⟩:=hOrder
 have hEnd':leP A (A.add start L) T:=by rwa [hEq]
 have hExit':StateIn3514 A P (num M q) (num M b) n T (A.add start L) W [22,q]:=by rwa [hEq]
 obtain ⟨k,hk,hX,hPre,hF,hW,hB,hWH,hM,hCH,hC⟩:=firstExitSemantic3538 A P raw q b states n T start L W F fh ch w width total remain
   hTrace hEnd' hf hc hw hp hm hBase hExit' hFlag hWidthHead hCapHead hCandidate hBlank hMeasure hCap hCert
 rcases (le_lt_or_eq A C _ _).mp hk with hlt|he
 · have hlt':ltP A (A.add start k) r:=by rw [←hEq];exact add_lt_mono_left A C _ _ _ hlt
   exact False.elim (hEarlier _ (add_ge_left A _ _) hlt' hX)
 · subst k; rw [hEq] at hF hW hB hWH hM hCH hC
   exact ⟨hF,hW,hB,hWH,hM,hCH,hC⟩
#print axioms orderedExitSemantic3570
end ATG.PAResearch.L3538

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3506
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
theorem rejectEndpointCarry3570(q b n T origin r W w width ip:A.α)
 (hFrame:EchoFrame3426 A P q b n T origin r W (num M 22) ip (M).one)
 (hTape:WitnessTape3434 A P q b n T r W w width):
 CarryFrame3506 A P q b n T r W w width A.zero ip:=by
 have hOne:(M).one=sc M A.zero:=by
   rw [scEq3005 A P A.zero,oneNum3370 A P,numSucc2973 A P 0]
   rfl
 exact carryBase3506 A P q b n T r W w width ip hTape hFrame.1 hFrame.2.1 (hOne ▸ hFrame.2.2.1)
#print axioms rejectEndpointCarry3570
end ATG.PAResearch.L3554


namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem rightPrefix3578(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width h L k0:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLen:A.add h L=sc M width)(hk0:leP A k0 L)
 (hPos:ltP A A.zero h)
 (hTape:WitnessTape3434 A P (num M q) (num M b) n T start W x width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T start start W (num M 27) ip h)
 (hTable:StdRight3506 raw q b):
 EchoFrame3426 A P (num M q) (num M b) n T start (A.add start k0) W (num M 27) ip (A.add h k0):=by
 let ρ:=rightEnv3506 A L (num M q) (num M b) n T start start W ip h
 have h0:feval E (Arithmetic.push A.zero ρ) rightD3506:=
  (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0,(C).add0];exact hBase)
 have hstep(k:A.α)(hprev:feval E (Arithmetic.push k ρ) rightD3506):
  feval E (Arithmetic.push (A.succ k) ρ) rightD3506:=by
   apply (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hK
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hltHead:ltP A (A.add h k) (sc M width):=hLen ▸ (add_lt_mono_left A C _ _ h hlt)
   have hHead:leP A (A.add h k) T:=le_trans A C _ _ _ (lt_le A _ _ hltHead) hWidth
   have hHeadPos:ltP A A.zero (A.add h k):=lt_le_trans A C _ _ _ hPos (add_ge_left A h k)
   obtain he|⟨p,hp⟩:=zero_or_succ A C (A.add h k)
   · exact False.elim (lt_irrefl A C _ (he ▸ hHeadPos))
   have hp':A.add h k=sc M p:=by simpa only [scEq3005 A P] using hp
   have hP:ltP A p width:=by
     have h:=hltHead
     simp only [hp',scEq3005 A P] at h
     exact (succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp h)
   obtain ⟨tr,htr,hRead,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hP
   obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
   have hRead':pairAtI M W (cellAtI M (num M q) (num M b) n T start J (A.add h k)) (num M tr):=hp'.symm ▸ hRead
   have hm:moveI M (A.add h k) (A.add h (A.succ k)) (num M 2):=
     Or.inr (Or.inr ⟨rfl,by rw [shiftedSucc2989 A P]⟩)
   have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
   have hNext:=echoStep3426 A P raw q b 27 a tr 27 2 1 hq (by omega)
     n T start (A.add start k) ip ip (A.add h k) (A.add h (A.succ k)) W F hTrace hi hHead hip hSym hRead'
     ((rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
     (hTable.1 a tr ha htr) hm hIM
   simpa only [shiftedSucc2989 A P] using hNext
 exact (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C rightD3506 ρ h0 hstep k0) hk0
#print axioms rightPrefix3578
end ATG.PAResearch.L3506


namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Fully checked same-width advance from actual carry state to
-- consume_start. Exactly width+1 physical transitions.
include P in
theorem sameWidthCoverage3578(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:CarryWithin3498 A P x width)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b):
 ∀t,leP A start t→ltP A t (sc M (A.add start width))→
  StateIn3514 A P (num M q) (num M b) n T t W [22,27]:=by
 obtain ⟨_,cut,hcut,hones,hz,hNew,hLow,hHigh⟩:=hAdvance
 have hCut:leP A cut width:=lt_le A _ _ hcut
 have hi:ltP A (A.add start cut) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hcut) hEnd
 have hFrame:=carryAll3506 A P raw q b (by omega) n T start ip W F x width cut hTrace
  (lt_le A _ _ hi) hWidth hip hCut hones hBase hOne
 obtain ⟨hs,hin,hh,ht⟩:=carryPivot3506 A P raw q b hq n T (A.add start cut) ip W F x width cut hTrace
  hi hWidth hip hcut hz hNew hLow hHigh hFrame hZero
 obtain ⟨L,hL⟩:leP A (A.succ cut) width:=(succ_le_lt A C _ _).mpr hcut
 have hL':A.add (sc M (A.succ cut)) L=sc M width:=by
  rw [scEq3005 A P,scEq3005 A P,succ_add A C,hL]
 have hRow:A.add (sc M (A.add start cut)) L=A.add start width:=by
  rw [shiftedSucc2989 A P,add_assoc A C,hL]
 have hPos:ltP A A.zero (sc M (A.succ cut)):=by
  rw [scEq3005 A P]
  exact le_lt_trans A C _ _ _ (zero_le A C _) (lt_self_succ A C _)
 have hEcho:EchoFrame3426 A P (num M q) (num M b) n T (sc M (A.add start cut)) (sc M (A.add start cut)) W
    (num M 27) ip (sc M (A.succ cut)):=⟨hs,hin,hh,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩

 intro t hlo hhi
 by_cases hleft:leP A t (A.add start cut)
 · obtain ⟨k,hk⟩:=hlo
   subst t
   obtain ⟨d,hd⟩:=hleft
   rw [add_assoc A C] at hd
   have hk':leP A k cut:=⟨d,add_cancel_left A C _ _ _ hd⟩
   have hB:leP A (A.add start k) T:=le_trans A C _ _ _ (add_mono_left A C _ _ start hk') (lt_le A _ _ hi)
   have hf:=carryAll3506 A P raw q b (by omega) n T start ip W F x width k hTrace hB hWidth hip
     (le_trans A C _ _ _ hk' hCut) (fun j hj=>hones j (lt_le_trans A C _ _ _ hj hk')) hBase hOne
   exact ⟨22,by simp,hf.1⟩
 · have hlt:ltP A (A.add start cut) t:=by
     by_contra hn;exact hleft (not_lt_le A C _ _ hn)
   have hstart:leP A (sc M (A.add start cut)) t:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hlt
   have htop:leP A t (A.add start width):=by rw [scEq3005 A P] at hhi;exact (lt_succ_le A C _ _).mp hhi
   obtain ⟨k,hk⟩:=hstart
   subst t
   obtain ⟨d,hd⟩:=htop
   rw [←hRow,add_assoc A C] at hd
   have hk':leP A k L:=⟨d,add_cancel_left A C _ _ _ hd⟩
   have hRun:=rightPrefix3578 A P raw q b hq n T (sc M (A.add start cut)) ip W F (A.succ x) width (sc M (A.succ cut)) L k
     hTrace (hRow.symm ▸ lt_le A _ _ hEnd) hWidth hip hL' hk' hPos ht hEcho hRight
   exact ⟨27,by simp,hRun.1⟩
#print axioms sameWidthCoverage3578
end ATG.PAResearch.L3506





namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3506 ATG.PAResearch.L3514 ATG.PAResearch.L3418
open ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

local notation "V" => num M 3

-- Complete actual next-width candidate envelope: from all-one old
-- width w<n to successor zero word width w+1 and state8 in w+3 rows.
-- Actual measured-width tape is preserved and width head advances
-- exactly one slot; spare tail blank invariant survives.
include P in
theorem growWidthCoverage3578(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (sc M (sc M (A.add start width))) T)
 (hWidth:leP A (sc M (A.succ width)) T)(hip:leP A ip (sc M n))
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hAdvance:GrowWidth3498 A P x width n)
 (hWH:(M).bit (headAtI M (num M q) (num M b) n T start V width) W)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hMeasured:Measured3394 A P (num M q) (num M b) n T start n W)
 (hMeasureBound:leP A (sc M n) T)
 (hOne:StdCarryOne3506 raw q b)(hE1:StdWidthEcho3514 raw q b 22 1)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0):
 ∀t,leP A start t→ltP A t (sc M (sc M (sc M (A.add start width))))→
  StateIn3514 A P (num M q) (num M b) n T t W [22,28,35]:=by
 let i:=A.add start width
 have hi1:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hEnd)
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi1)
 have hOld:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 have hCarry:=carryAll3506 A P raw q b (by omega) n T start ip W F x width width hTrace (lt_le A _ _ hi) hOld hip
   (le_refl A C _) hAdvance.2.1 hBase hOne
 have hWidth1:=carryWidthStable3514 A P raw q b (by omega) n T start ip W F x width width hTrace
  (lt_le A _ _ hi) hOld hip (le_refl A C _) hAdvance.2.1 hBase hWH hOne hE1
 have hBlank1:=carryBlank3514 A P raw q b (by omega) n T start ip W F x width width hTrace
  (lt_le A _ _ hi) hOld hip (le_refl A C _) hAdvance.2.1 hBase hBlank hOne
 have hMeas1:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth1.2 hMeasured
 obtain ⟨hOver,hWH2,hWidth2⟩:=overflowMarker3506 A P raw q b (by omega) n T i ip W F x width hTrace hi hOld hip hCarry hWidth1.1 hWidthTable hOverflow
 have hMeas2:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hWidth2 hMeas1

 have hRight:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M width)) (num M 2):=
  (pairTransport3245 A P W W _ _ _ (hOver.2.2.2 (sc M width) hOld).1 (hOver.2.2.2 (sc M width) hOld).2).mp hCarry.2.2.2.2.1
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hWR:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) V (sc M width)) (num M 1):=by
  have h:=hMeas2.1 width hAdvance.1
  rw [scEq3005 A P width];exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,h.1,h.2⟩)
 have hm:moveI M (sc M width) (sc M (A.succ width)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P width]⟩)
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs35,_,_,_,_,_⟩:=widthStep3426 A P raw q b 28 a 2 1 35 0 2 1 (by omega) (by omega)
  n T (sc M i) ip ip (sc M width) (sc M (A.succ width)) (sc M width) W F hTrace hi1 hOld hip hOver.1 hOver.2.1
  hSym hOver.2.2.1 hRight hOld hWH2 hWR (hGrow.1 a ha) hm hIM
 intro t hlo hhi
 by_cases hleft:leP A t i
 · obtain ⟨k,hk⟩:=hlo
   subst t
   obtain ⟨d,hd⟩:=hleft
   change A.add (A.add start k) d=A.add start width at hd
   rw [add_assoc A C] at hd
   have hk':leP A k width:=⟨d,add_cancel_left A C _ _ _ hd⟩
   have hB:leP A (A.add start k) T:=le_trans A C _ _ _ (add_mono_left A C _ _ start hk') (lt_le A _ _ hi)
   have hf:=carryAll3506 A P raw q b (by omega) n T start ip W F x width k hTrace hB hOld hip hk'
     (fun j hj=>hAdvance.2.1 j (lt_le_trans A C _ _ _ hj hk')) hBase hOne
   exact ⟨22,by simp,hf.1⟩
 · have hlt:ltP A i t:=by by_contra hn;exact hleft (not_lt_le A C _ _ hn)
   rcases threePositions3554 A P i t (lt_le A _ _ hlt) hhi with he|he|he
   · exact ⟨22,by simp,he.symm ▸ hCarry.1⟩
   · exact ⟨28,by simp,he.symm ▸ hOver.1⟩
   · exact ⟨35,by simp,he.symm ▸ hs35⟩
#print axioms growWidthCoverage3578
end ATG.PAResearch.L3538

namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem quietByCoverage3578(raw:List Bool)(q b j:Nat)(hj:j<5)(states:List Nat)
 (n T start r W F h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A r T)(hOrder:leP A start r)(ho:leP A h T)
 (hCover:∀t,leP A start t→ltP A t r→StateIn3514 A P (N q) (N b) n T t W states)
 (hLive:∀s∈states,s<q)(hQuiet:∀s∈states,StdQuietTape3538 raw q b s j true)
 (hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W):
 QuietFrame3538 A P (N q) (N b) n T start r W h j true:=by
 obtain ⟨L,hEq⟩:=hOrder
 have hRows(k:A.α)(hk:ltP A k L):∃s:Nat,s<q∧
    (M).bit (stateAtI M (N q) (N b) n T (A.add start k) (N s)) W∧StdQuietTape3538 raw q b s j true:=by
   have hlt:ltP A (A.add start k) r:=hEq ▸ (add_lt_mono_left A C _ _ start hk)
   obtain ⟨s,hs,hSt⟩:=hCover _ (add_ge_left A _ _) hlt
   exact ⟨s,hLive s hs,hSt,hQuiet s hs⟩
 have hQ:=quietTapeSegment3538 A P raw q b j true hj n T start L W F h hTrace (by rwa [hEq]) ho hRows (fun _=>hHead)
 rwa [hEq] at hQ
include P in
theorem controlByCoverage3578(raw:List Bool)(q b:Nat)(states:List Nat)
 (n T start r W F fh total remain:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A r T)(hOrder:leP A start r)(hf:leP A fh T)(hp:leP A (sc M total) T)
 (hCover:∀t,leP A start t→ltP A t r→StateIn3514 A P (N q) (N b) n T t W states)
 (hLive:∀s∈states,s<q)
 (hQuiet0:∀s∈states,StdQuietTape3538 raw q b s 0 true)
 (hQuiet4:∀s∈states,StdQuietTape3538 raw q b s 4 true)
 (hFlag:FlagZero3530 A P (N q) (N b) n T start W fh)
 (hCapHead:(M).bit (headAtI M (N q) (N b) n T start (N 4) (sc M total)) W)
 (hCap:CapTape3522 A P (N q) (N b) n T start W total remain):
 FlagZero3530 A P (N q) (N b) n T r W fh∧
 (M).bit (headAtI M (N q) (N b) n T r (N 4) (sc M total)) W∧
 CapTape3522 A P (N q) (N b) n T r W total remain:=by
 have hQ0:=quietByCoverage3578 A P raw q b 0 (by decide) states n T start r W F fh hTrace hEnd hOrder hf hCover hLive hQuiet0 hFlag.1
 have hQ4:=quietByCoverage3578 A P raw q b 4 (by decide) states n T start r W F (sc M total) hTrace hEnd hOrder hp hCover hLive hQuiet4 hCapHead
 exact ⟨⟨hQ0.2 rfl,quietPair3538 A P _ _ _ _ _ _ _ _ _ _ hQ0.1 hf hFlag.2⟩,hQ4.2 rfl,quietCap3538 A P _ _ _ _ _ _ _ _ _ hQ4.1 hp hCap⟩
#print axioms quietByCoverage3578
#print axioms controlByCoverage3578
end ATG.PAResearch.L3538

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3514 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3522
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem rejectOrdinalFull3578(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T start ip W F x width fh total remain:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (sc M (sc M (A.add start width))) T)
 (hWidth:leP A width n)(hMeasureBound:leP A (sc M n) T)(hip:leP A ip (sc M n))
 (hCandidate:Candidate3498 A P x width)
 (hBase:CarryFrame3506 A P (N q) (N b) n T start W x width A.zero ip)
 (hWH:(M).bit (headAtI M (N q) (N b) n T start (N 3) width) W)
 (hBlank:BlankTail3514 A P (N q) (N b) n T start W width)
 (hMeasured:Measured3394 A P (N q) (N b) n T start n W)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hNo:StdStatusNo3514 raw q b)
 (hf:leP A fh T)(hp:leP A (sc M total) T)
 (hFlag0:FlagZero3530 A P (N q) (N b) n T start W fh)
 (hCapHead:(M).bit (headAtI M (N q) (N b) n T start (N 4) (sc M total)) W)
 (hCap:CapTape3522 A P (N q) (N b) n T start W total remain)
 (hQuiet0:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 0 true)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true):
 (∃r width',leP A start r∧leP A r (sc M (sc M (sc M (A.add start width))))∧
   leP A width' n∧Candidate3498 A P (A.succ x) width'∧
   (M).bit (stateAtI M (N q) (N b) n T r (N 8)) W∧
   (M).bit (inputAtI M (N q) (N b) n T r ip) W∧
   (M).bit (headAtI M (N q) (N b) n T r (N 2) (sc M width')) W∧
   WitnessTape3434 A P (N q) (N b) n T r W (A.succ x) width'∧
   (M).bit (headAtI M (N q) (N b) n T r (N 3) width') W∧
   Measured3394 A P (N q) (N b) n T r n W∧BlankTail3514 A P (N q) (N b) n T r W width'∧
   FlagZero3530 A P (N q) (N b) n T r W fh∧
   (M).bit (headAtI M (N q) (N b) n T r (N 4) (sc M total)) W∧
   CapTape3522 A P (N q) (N b) n T r W total remain)∨
 (ExhaustWidth3498 A P x width n∧
  (M).bit (stateAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) (N (q+1))) W):=by
 have hw:leP A (sc M width) T:=by
   obtain ⟨d,hd⟩:=hWidth
   apply le_trans A C _ _ _ _ hMeasureBound
   rw [scEq3005 A P width,scEq3005 A P n]
   exact ⟨d,by rw [succ_add A C,hd]⟩
 have hEnd0:ltP A (A.add start width) T:=
   lt_le_trans A C _ _ _ (scLt3442 A P _) (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hEnd))
 rcases candidateAdvance3498 A P x width n hCandidate hWidth with hc|hg|he
 · obtain ⟨hS,hI,hH,hW,hWH',hM,hB⟩:=sameWidthFull3530 A P raw q b (by omega) n T start ip W F x width
     hTrace hEnd0 hw hip hBase hc hWH hBlank hMeasured hMeasureBound hOne hZero hRight hE1 hE0 hER
   have hCov:=sameWidthCoverage3578 A P raw q b (by omega) n T start ip W F x width hTrace hEnd0 hw hip hBase hc hOne hZero hRight
   have hBound:leP A (sc M (A.add start width)) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd0
   have hOrd:leP A start (sc M (A.add start width)):=le_trans A C _ _ _ (add_ge_left A _ _) (scLe3442 A P _)
   have hSub:∀s:Nat,s∈[22,27]→s∈[22,27,28,35]:=by
     intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl <;> simp
   have hLive:∀s:Nat,s∈[22,27]→s<q:=by
     intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl <;> omega
   have hCtrl:=controlByCoverage3578 A P raw q b [22,27] n T start (sc M (A.add start width)) W F fh total remain
     hTrace hBound hOrd hf hp hCov hLive (fun s hs=>hQuiet0 s (hSub s hs)) (fun s hs=>hQuiet4 s (hSub s hs)) hFlag0 hCapHead hCap
   exact Or.inl ⟨sc M (A.add start width),width,
     le_trans A C _ _ _ (add_ge_left A _ _) (scLe3442 A P _),
     le_trans A C _ _ _ (scLe3442 A P _) (scLe3442 A P _),
     hWidth,hc.1,hS,hI,hH,hW,hWH',hM,hB,hCtrl⟩
 · have hw':leP A (A.succ width) n:=(succ_le_lt A C _ _).mpr hg.1
   have hwT:leP A (sc M (A.succ width)) T:=by
     obtain ⟨d,hd⟩:=hw'
     apply le_trans A C _ _ _ _ hMeasureBound
     rw [scEq3005 A P (A.succ width),scEq3005 A P n]
     exact ⟨d,by rw [succ_add A C,hd]⟩
   obtain ⟨hS,hI,hH,hW,hWH',hM,hB⟩:=growWidthFull3538 A P raw q b hq n T start ip W F x width
     hTrace hEnd hwT hip hBase hg hWH hBlank hMeasured hMeasureBound hOne hE1 hWidthTable hOverflow hGrow hE28 hE35
   have hWH'':(M).bit (headAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) (N 3) (A.succ width)) W:=by
     rw [←scEq3005 A P width];exact hWH'
   have hCov:=growWidthCoverage3578 A P raw q b hq n T start ip W F x width
     hTrace hEnd hwT hip hBase hg hWH hBlank hMeasured hMeasureBound hOne hE1 hWidthTable hOverflow hGrow hE28 hE35
   have hBound:leP A (sc M (sc M (sc M (A.add start width)))) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
   have hOrd:leP A start (sc M (sc M (sc M (A.add start width)))):=le_trans A C _ _ _ (add_ge_left A _ _) (next3Le3442 A P _)
   have hSub:∀s:Nat,s∈[22,28,35]→s∈[22,27,28,35]:=by
     intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl|rfl <;> simp
   have hLive:∀s:Nat,s∈[22,28,35]→s<q:=by
     intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl|rfl <;> omega
   have hCtrl:=controlByCoverage3578 A P raw q b [22,28,35] n T start (sc M (sc M (sc M (A.add start width)))) W F fh total remain
     hTrace hBound hOrd hf hp hCov hLive (fun s hs=>hQuiet0 s (hSub s hs)) (fun s hs=>hQuiet4 s (hSub s hs)) hFlag0 hCapHead hCap
   exact Or.inl ⟨sc M (sc M (sc M (A.add start width))),A.succ width,
      le_trans A C _ _ _ (add_ge_left A _ _) (next3Le3442 A P _),le_refl A C _,hw',hg.2.2.2.1,hS,hI,hH,hW,hWH'',hM,hB,hCtrl⟩
 · have hEq:width=n:=he.1
   subst width
   exact Or.inr ⟨he,fullExhaust3514 A P raw q b (by omega) n T start ip W F x hTrace hEnd hMeasureBound hip he.2.1 hBase hWH hMeasured
     hOne hE1 hWidthTable hOverflow hFlag hNo⟩
#print axioms rejectOrdinalFull3578
end ATG.PAResearch.L3554
