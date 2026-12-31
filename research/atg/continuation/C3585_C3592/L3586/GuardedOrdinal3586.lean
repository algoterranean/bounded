import OrdinalCoverage3578
import PaidTest3578
import FlagRow3530
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 0

-- State28 on an actual nonoverflow measured-width symbol.
def StdFlagGuard3586(raw:List Bool)(q b s:Nat):Prop:=
 ∀a w1 w2 w4:Nat,a≤3→w1≤2→w2≤2→w4≤2→
 let r:=stdScan3362 s a 0 w1 w2 1 w4
 StdPair3362 raw (stdAction3362 q b r 0) 0∧
 StdPair3362 raw (stdAction3362 q b r 6) 1

include P in
theorem flagGuardRow3586(raw:List Bool)(q b s:Nat)(hs:s<q)
 (n T i W F h hw:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(ho:leP A h T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
 (hWB:leP A hw T)
 (hWH:(M).bit (headAtI M (num M q) (num M b) n T i (num M 3) hw) W)
 (hWT:pairAtI M W (cellAtI M (num M q) (num M b) n T i (num M 3) hw) (num M 1))
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T i W h)
 (hTable:StdFlagGuard3586 raw q b s):
 FlagZero3530 A P (num M q) (num M b) n T (sc M i) W h:=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 let S:=num M s
 have hSL:ltP A S q':=numLt3362 A P s q hs
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨p,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
 obtain ⟨old,hold,hOld,hVal⟩:=hread.1
 obtain ⟨p,_,_,hu⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 0 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 0 (by decide)))).1
 have he:old=h:=((hu old hold).mp hOld).trans ((hu h ho).mp hFlag.1).symm
 subst old
 have he:w0=num M 0:=pairUnique3229 A P W _ _ _ hVal hFlag.2
 subst w0
 obtain ⟨oldW,holdW,hOldW,hValW⟩:=hread.2.2.2.1
 obtain ⟨pW,_,_,huW⟩:=(hShape.2.2 (num M 3) (lt_le A _ _ (tapeLt3370 A P 3 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 3 (by decide)))).1
 have heW:oldW=hw:=((huW oldW holdW).mp hOldW).trans ((huW hw hWB).mp hWH).symm
 subst oldW
 have he3:w3=num M 1:=pairUnique3229 A P W _ _ _ hValW hWT
 subst w3
 obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
 subst a;subst w1;subst w2;subst w4
 let r:=stdScan3362 s aa 0 v1 v2 1 v4
 have hScan:scanRowI M S (num M aa) (num M 0) (num M v1) (num M v2) (num M 1) (num M v4)=num M r:=scanNum3362 A P s aa 0 v1 v2 1 v4
 rw [hScan] at hwork
 obtain ⟨hW,hM⟩:=hTable aa v1 v2 v4 haa hv1 hv2 hv4
 have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M 0):=by
  rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
 have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M 1):=by
  rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
 obtain ⟨new,_,hNew,hm,hCells⟩:=chosenWork3330 A P q' b' n T i (num M r) e W J h (num M 0) (num M 1)
  (tapeLt3370 A P 0 (by decide)) hShape hwork ho hFlag.1 hwr hmv
 have he:new=h:=moveUnique3269 A P _ _ _ _ hm (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 subst new
 exact ⟨hNew,(hCells h ho).1 rfl⟩

#print axioms flagGuardRow3586
end ATG.PAResearch.L3530





namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3506 ATG.PAResearch.L3514 ATG.PAResearch.L3418
open ATG.PAResearch.L3554 ATG.PAResearch.L3530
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
theorem growWidthFlag3586(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T start ip W F x width fh:A.α)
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
 (hGrow:StdGrow3426 raw q b)
 (hf:leP A fh T)(hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35):
 FlagZero3530 A P (num M q) (num M b) n T (sc M (sc M (sc M (A.add start width)))) W fh:=by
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
 have hRow: A.add start (A.succ width)=sc M i:=by rw [(C).addS,scEq3005 A P]
 have hSt22(k:A.α)(hk:ltP A k (A.succ width)):
   (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M 22)) W:=by
   have hk':leP A k width:=(lt_succ_le A C _ _).mp hk
   have hB:leP A (A.add start k) T:=le_trans A C _ _ _ (add_mono_left A C _ _ start hk') (lt_le A _ _ hi)
   have hc:=carryAll3506 A P raw q b (by omega) n T start ip W F x width k hTrace hB hOld hip hk'
      (fun j hj=>hAdvance.2.1 j (lt_le_trans A C _ _ _ hj hk')) hBase hOne
   exact hc.1
 have hF22:=flagQuietSegment3530 A P raw q b 22 (by omega) n T start (A.succ width) W F fh hTrace
   (by rw [hRow];exact lt_le A _ _ hi1) hf hSt22 hFlag hQ22
 rw [hRow] at hF22
 have hF28:=flagGuardRow3586 A P raw q b 28 (by omega) n T (sc M i) W F fh (sc M width)
   hTrace hi1 hf hOver.1 hOld hWH2 hWR hF22 hQ28
 exact flagQuietRow3530 A P raw q b 35 (by omega) n T (sc M (sc M i)) W F fh hTrace hEnd hf hs35 hF28 hQ35
#print axioms growWidthFlag3586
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
theorem rejectOrdinalGuarded3586(raw:List Bool)(q b:Nat)(hq:35<q)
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
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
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
     hTrace hBound hOrd hf hp hCov hLive hQuiet0 (fun s hs=>hQuiet4 s (hSub s hs)) hFlag0 hCapHead hCap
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
   have hFlagR:=growWidthFlag3586 A P raw q b hq n T start ip W F x width fh hTrace hEnd hwT hip hBase hg hWH hBlank hMeasured hMeasureBound hOne hE1 hWidthTable hOverflow hGrow hf hFlag0 hQ22 hQ28 hQ35
   have hQ4:=quietByCoverage3578 A P raw q b 4 (by decide) [22,28,35] n T start (sc M (sc M (sc M (A.add start width)))) W F (sc M total)
     hTrace hBound hOrd hp hCov hLive (fun s hs=>hQuiet4 s (hSub s hs)) hCapHead
   have hCtrl:FlagZero3530 A P (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) W fh∧
     (M).bit (headAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) (N 4) (sc M total)) W∧
     CapTape3522 A P (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) W total remain:=
     ⟨hFlagR,hQ4.2 rfl,quietCap3538 A P _ _ _ _ _ _ _ _ _ hQ4.1 hp hCap⟩
   exact Or.inl ⟨sc M (sc M (sc M (A.add start width))),A.succ width,
      le_trans A C _ _ _ (add_ge_left A _ _) (next3Le3442 A P _),le_refl A C _,hw',hg.2.2.2.1,hS,hI,hH,hW,hWH'',hM,hB,hCtrl⟩
 · have hEq:width=n:=he.1
   subst width
   exact Or.inr ⟨he,fullExhaust3514 A P raw q b (by omega) n T start ip W F x hTrace hEnd hMeasureBound hip he.2.1 hBase hWH hMeasured
     hOne hE1 hWidthTable hOverflow hFlag hNo⟩
#print axioms rejectOrdinalGuarded3586
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem paidCandidateStep3586(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T i ip W fh total pred L:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (N 3) m)))
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T i W w width)
 (hCHead:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 2) (sc M width)) W)
 (hBase:CapEcho3522 A P (N q) (N b) (A.mul (N 3) m) T i i W (N 8) ip (sc M total))
 (hCapEnd:ltP A (A.add (pivotRow3530 A i L) L) T)(hLen:A.add L (A.succ pred)=total)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (hBudget:leP A (A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))) T)
 (h22:22<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hFlag:FlagZero3530 A P (N q) (N b) (A.mul (N 3) m) T i W fh)
 (hWH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 3) width) W)
 (hCH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 4) (sc M total)) W)
 (hBlank:BlankTail3514 A P (N q) (N b) (A.mul (N 3) m) T i W width)
 (hMeasure:Measured3394 A P (N q) (N b) (A.mul (N 3) m) T i (A.mul (N 3) m) W)
 (hCap:CapTape3522 A P (N q) (N b) (A.mul (N 3) m) T i W total (A.succ pred)) 
 (h35:35<q)(hWN:leP A width (A.mul (N 3) m))
 (hMore:ltP A (sc M (sc M (A.add (A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))) width))) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true):
 let n:=A.mul (N 3) m
 let B:=A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))
 ∃r,leP A i r∧leP A r B∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) n T t W [22,q])∧
 ((GlobalRawVerifier M F w m∧(M).bit (stateAtI M (N q) (N b) n T r (N q)) W)∨
  (¬GlobalRawVerifier M F w m∧(M).bit (stateAtI M (N q) (N b) n T r (N 22)) W∧
  ((∃r' width' ip',leP A r r'∧leP A r' (sc M (sc M (sc M (A.add r width))))∧
    leP A width' n∧Candidate3498 A P (A.succ w) width'∧leP A ip' (sc M n)∧
    CapEcho3522 A P (N q) (N b) n T r' r' W (N 8) ip' (sc M total)∧
    (M).bit (headAtI M (N q) (N b) n T r' (N 2) (sc M width')) W∧
    WitnessTape3434 A P (N q) (N b) n T r' W (A.succ w) width'∧
    (M).bit (headAtI M (N q) (N b) n T r' (N 3) width') W∧
    Measured3394 A P (N q) (N b) n T r' n W∧BlankTail3514 A P (N q) (N b) n T r' W width'∧
    FlagZero3530 A P (N q) (N b) n T r' W fh∧
    CapTape3522 A P (N q) (N b) n T r' W total pred)∨
   (ExhaustWidth3498 A P w width n∧(M).bit (stateAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add r width)))) (N (q+1))) W)))):=by
 dsimp only
 let n:=A.mul (N 3) m
 obtain ⟨r,ip',yes,hlo,hr,hYes,hEarly,hFrame,hFlagR,hTapeR,hBlankR,hWHR,hMR,hCHR,hCapR⟩:=
   paidTestEnvelope3578 A P raw q b inside outside states F m w width T i ip W fh total pred L hNon hF hFM hGrammar hW hWM
     hTrace hMachine hInner hClose hShort hOpenStates hWidth hip hTape hCHead hBase hCapEnd hLen hCapTable hOther
     hFlag8 hFlag10 hFlag12 hBudget h22 hOutside hSeal hRewind hEcho hFinal
     hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hFlag hWH hCH hBlank hMeasure hCap
 refine ⟨r,hlo,hr,hEarly,?_⟩
 cases yes
 · have hNeg:¬GlobalRawVerifier M F w m:=fun h=>Bool.noConfusion (hYes.mpr h)
   have hRT:leP A r T:=le_trans A C _ _ _ hr hBudget
   obtain ⟨p,hp',hu⟩:=(hTrace.shape r hRT).2.1
   have hInp:(M).bit (inputAtI M (N q) (N b) n T r p) W:=(hu p hp').mpr rfl
   have hOne':(M).one=sc M A.zero:=by rw [scEq3005 A P A.zero,oneNum3370 A P,numSucc2973 A P 0];rfl
   have hCarry:=carryBase3506 A P (N q) (N b) n T r W w width p hTapeR hFrame.1 hInp (hOne' ▸ hFrame.2.2.1)
   have hCan:Candidate3498 A P w width:=by unfold Candidate3498;rw [←scEq3005 A P];exact hW
   have hEnd:ltP A (sc M (sc M (A.add r width))) T:=by
     apply le_lt_trans A C _ _ _ ?_ hMore
     simp only [scEq3005 A P]
     have hAdd:leP A (A.add r width) (A.add (A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))) width):=by
       rw [add_comm A C r width,add_comm A C _ width]
       exact add_mono_left A C _ _ width hr
     obtain ⟨d,hd⟩:=hAdd
     exact ⟨d,by rw [succ_add A C,succ_add A C,hd]⟩
   refine Or.inr ⟨hNeg,hFrame.1,?_⟩
   rcases rejectOrdinalGuarded3586 A P raw q b h35 n T r p W F w width fh total pred hTrace hEnd hWN hm hp'
     hCan hCarry hWHR hBlankR hMR hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35 hExFlag hExNo
     hf hp hFlagR hCHR hCapR hQuiet0 hQ22 hQ28 hQ35 hQuiet4 with hNext|hEx
   · obtain ⟨r',width',hLo,hHi,hWidth',hCan',hSt,hInput,hCHead',hTape',hWH',hM',hB',hFlag',hCH',hCap'⟩:=hNext
     exact Or.inl ⟨r',width',p,hLo,hHi,hWidth',hCan',hp',⟨hSt,hInput,hCH',fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩,hCHead',hTape',hWH',hM',hB',hFlag',hCap'⟩
   · exact Or.inr hEx
 · exact Or.inl ⟨hYes.mp rfl,hFrame.1⟩
#print axioms paidCandidateStep3586
end ATG.PAResearch.L3554
