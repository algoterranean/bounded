import CapPrefix3530
import WidthSegment3514
import CandidateStable3402
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522 ATG.PAResearch.L3514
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

local notation "K" => num M 2
local notation "V" => num M 3

-- Echo the entire actual candidate and measured-width tapes while
-- moving only the cap tape. Fixed state and actual input position are
-- established by the phase induction, not a replacement computation.
def CapOtherStable3530(q b n T start row W cHead wHead:A.α):Prop:=
 StableCandidate3402 A P q b n T start row W cHead∧
 WidthStable3514 A P q b n T start row W wHead

include P in
theorem capOtherTrans3530(q b n T i j k W cHead wHead:A.α)
 (h1:CapOtherStable3530 A P q b n T i j W cHead wHead)
 (h2:CapOtherStable3530 A P q b n T j k W cHead wHead):
 CapOtherStable3530 A P q b n T i k W cHead wHead:=by
 exact ⟨⟨h2.1.1,fun p hp=>⟨(h1.1.2 p hp).1.trans (h2.1.2 p hp).1,(h1.1.2 p hp).2.trans (h2.1.2 p hp).2⟩⟩,
        ⟨h2.2.1,fun p hp=>⟨(h1.2.2 p hp).1.trans (h2.2.2 p hp).1,(h1.2.2 p hp).2.trans (h2.2.2 p hp).2⟩⟩⟩

include P in
theorem capOtherSegment3530(raw:List Bool)(q b s:Nat)(hs:s<q)(hs3:s≠3)(hs4:s≠4)
 (n T start L ip W F cHead wHead:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hip:leP A ip (sc M n))(hc:leP A cHead T)(hw:leP A wHead T)
 (hStates:∀k,ltP A k L→
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M s)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add start k) ip) W)
 (hCHead:(M).bit (headAtI M (num M q) (num M b) n T start K cHead) W)
 (hWHead:(M).bit (headAtI M (num M q) (num M b) n T start V wHead) W)
 (hCand:StdCandidateWidth3402 raw q b s)
 (hWidth:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b s tr):
 CapOtherStable3530 A P (num M q) (num M b) n T start (A.add start L) W cHead wHead:=by
 have hStable:=stableCandidateSegment3402 A P raw q b s hs hs3 L n T start W F cHead hTrace hCand hEnd hc
  (fun k hk=>⟨ip,hip,(hStates k hk).1,(hStates k hk).2,fun h=>False.elim (hs4 h)⟩) hCHead
 refine ⟨hStable,widthSegment3514 A P raw q b n T start L W F wHead hTrace hEnd hw ?_ hWHead⟩
 intro k hk
 have hr:leP A (A.add start k) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ start hk)) hEnd
 have hj:=tapeLt3370 A P 2 (by decide)
 obtain ⟨hShape,hCells⟩:=(hTrace.shape (A.add start k) hr).2.2 K (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 obtain ⟨p,_,hp,hu⟩:=hShape
 obtain ⟨tr,htr,hRead⟩:=hCells p hp
 obtain ⟨t,ht,he⟩:=finiteIndex2973 A P tr 2 htr
 subst tr
 exact ⟨s,t,hs,hWidth t ht,(hStates k hk).1,p,hp,(hu p hp).mpr rfl,hRead⟩

def StdCapOther3530(raw:List Bool)(q b:Nat):Prop:=
 (StdCandidateWidth3402 raw q b 8∧∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 8 tr)∧
 (StdCandidateWidth3402 raw q b 10∧∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 10 tr)∧
 (StdCandidateWidth3402 raw q b 12∧∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 12 tr)

-- Complete actual paid-cap envelope on other tapes: no intermediate
-- state/candidate/width frames supplied. Derive from cap prefix proofs.
include P in
theorem paidOther3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L cHead wHead:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (pivotRow3530 A start L) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hc:leP A cHead T)(hw:leP A wHead T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hCHead:(M).bit (headAtI M (num M q) (num M b) n T start K cHead) W)
 (hWHead:(M).bit (headAtI M (num M q) (num M b) n T start V wHead) W)
 (hTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b):
 CapOtherStable3530 A P (num M q) (num M b) n T start (paidRow3530 A start L) W cHead wHead:=by
 have hCap:=paidCap3530 A P raw q b hq n T start W F ip total pred L hTrace hEnd hip hSize hLen hTape hBase hTable
 have hPivotBound:leP A (pivotRow3530 A start L) T:=le_trans A C _ _ _
  (add_ge_left A (pivotRow3530 A start L) L) (lt_le A _ _ hEnd)
 have hSeekBound:leP A (seekRow3530 A start L) T:=le_trans A C _ _ _
  (lt_le A _ _ (lt_self_succ A C _)) hPivotBound
 have hOneBound:leP A (A.succ start) T:=le_trans A C _ _ _ (add_ge_left A (A.succ start) L) hSeekBound
 have hOne:(M).one=A.succ A.zero:=by rw [oneNum3370 A P,numSucc2973 A P 0];rfl
 have h1Row:A.add start (M).one=A.succ start:=by rw [hOne,(C).addS,(C).add0]
 have hState8(k:A.α)(hk:ltP A k (M).one):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M 8)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add start k) ip) W:=by
   have hK:k=A.zero:=by
    have h':leP A k A.zero:=(lt_succ_le A C _ _).mp
      (by rw [←hOne];exact hk)
    exact le_antisymm A C _ _ h' (zero_le A C _)
   subst k;rw [(C).add0];exact ⟨hBase.1,hBase.2.1⟩
 have h1:=capOtherSegment3530 A P raw q b 8 (by omega) (by decide) (by decide)
  n T start (M).one ip W F cHead wHead hTrace (by rw [h1Row];exact hOneBound) hip hc hw hState8 hCHead hWHead hOther.1.1 hOther.1.2
 rw [h1Row] at h1
 have h10Row:A.add (A.succ start) (A.succ L)=pivotRow3530 A start L:=by rw [(C).addS];rfl
 have hState10(k:A.α)(hk:ltP A k (A.succ L)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (A.succ start) k) (num M 10)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add (A.succ start) k) ip) W:=by
   obtain ⟨p,_,hF⟩:=capPrefixLeft3530 A P raw q b hq n T start W F ip total (A.succ pred) L k hTrace
    (by simpa only [scEq3005 A P,seekRow3530] using hSeekBound) hip hSize hLen hTape hBase hTable ((lt_succ_le A C _ _).mp hk)
   simpa only [scEq3005 A P] using And.intro hF.1 hF.2.1
 have h10:=capOtherSegment3530 A P raw q b 10 (by omega) (by decide) (by decide) n T (A.succ start) (A.succ L) ip W F cHead wHead
  hTrace (by rw [h10Row];exact hPivotBound) hip hc hw hState10 h1.1.1 h1.2.1 hOther.2.1.1 hOther.2.1.2
 rw [h10Row] at h10
 have h12Row:A.add (pivotRow3530 A start L) (A.succ L)=paidRow3530 A start L:=by rw [(C).addS];rfl
 have hState12(k:A.α)(hk:ltP A k (A.succ L)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (pivotRow3530 A start L) k) (num M 12)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add (pivotRow3530 A start L) k) ip) W:=by
   obtain ⟨p,_,hF⟩:=capPrefixRight3530 A P raw q b hq n T (pivotRow3530 A start L) W F ip total pred L k hTrace
    (lt_le A _ _ hEnd) hip hSize hLen hCap.2.2.2.1 hCap.2.2.1 hTable ((lt_succ_le A C _ _).mp hk)
   exact ⟨hF.1,hF.2.1⟩
 have h12:=capOtherSegment3530 A P raw q b 12 (by omega) (by decide) (by decide) n T (pivotRow3530 A start L) (A.succ L) ip W F cHead wHead
  hTrace (by rw [h12Row];exact (succ_le_lt A C _ _).mpr hEnd) hip hc hw hState12 h10.1.1 h10.2.1 hOther.2.2.1 hOther.2.2.2
 rw [h12Row] at h12
 exact capOtherTrans3530 A P _ _ _ _ _ _ _ _ _ _ (capOtherTrans3530 A P _ _ _ _ _ _ _ _ _ _ h1 h10) h12

#print axioms capOtherTrans3530
#print axioms capOtherSegment3530
#print axioms paidOther3530
end ATG.PAResearch.L3530
