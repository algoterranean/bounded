import CapEnvelope3530
import FlagSegment3530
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

-- Spent cap returns state5 with exact same candidate and measured
-- width tapes/cursors and flag0. This is a continuation status, not
-- global NO, and costs total+2 actual physical rows.
include P in
theorem spentEnvelope3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total cHead wHead fh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (seekRow3530 A start total) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hc:leP A cHead T)(hw:leP A wHead T)(hFH:leP A fh T)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total A.zero)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hCHead:(M).bit (headAtI M (num M q) (num M b) n T start K cHead) W)
 (hWHead:(M).bit (headAtI M (num M q) (num M b) n T start V wHead) W)
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hTable:StdCapConsume3522 raw q b)(hSpent:StdCapRow3402 raw q b 10 2 5 2 1)
 (hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10):
 CapEcho3522 A P (num M q) (num M b) n T start (A.succ (seekRow3530 A start total)) W (num M 5) ip A.zero∧
 CapTape3522 A P (num M q) (num M b) n T (A.succ (seekRow3530 A start total)) W total A.zero∧
 CapOtherStable3530 A P (num M q) (num M b) n T start (A.succ (seekRow3530 A start total)) W cHead wHead∧
 FlagZero3530 A P (num M q) (num M b) n T (A.succ (seekRow3530 A start total)) W fh:=by
 have hCap:=spentCap3530 A P raw q b hq n T start W F ip total hTrace hEnd hip hSize hTape hBase hTable hSpent
 have hSeekBound:leP A (seekRow3530 A start total) T:=lt_le A _ _ hEnd
 have hOneBound:leP A (A.succ start) T:=le_trans A C _ _ _ (add_ge_left A (A.succ start) total) hSeekBound
 have hOne:(M).one=A.succ A.zero:=by rw [oneNum3370 A P,numSucc2973 A P 0];rfl
 have h1Row:A.add start (M).one=A.succ start:=by rw [hOne,(C).addS,(C).add0]
 have hState8(k:A.α)(hk:ltP A k (M).one):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M 8)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add start k) ip) W:=by
   have hK:k=A.zero:=by
    have h':leP A k A.zero:=(lt_succ_le A C _ _).mp (by rw [←hOne];exact hk)
    exact le_antisymm A C _ _ h' (zero_le A C _)
   subst k;rw [(C).add0];exact ⟨hBase.1,hBase.2.1⟩
 have h1:=capOtherSegment3530 A P raw q b 8 (by omega) (by decide) (by decide) n T start (M).one ip W F cHead wHead
  hTrace (by rw [h1Row];exact hOneBound) hip hc hw hState8 hCHead hWHead hOther.1.1 hOther.1.2
 rw [h1Row] at h1
 have h10Row:A.add (A.succ start) (A.succ total)=A.succ (seekRow3530 A start total):=by rw [(C).addS];rfl
 have hState10(k:A.α)(hk:ltP A k (A.succ total)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (A.succ start) k) (num M 10)) W∧
  (M).bit (inputAtI M (num M q) (num M b) n T (A.add (A.succ start) k) ip) W:=by
   obtain ⟨p,_,hF⟩:=capPrefixLeft3530 A P raw q b hq n T start W F ip total A.zero total k hTrace
    (by simpa only [scEq3005 A P,seekRow3530] using hSeekBound) hip hSize ((C).add0 _) hTape hBase hTable ((lt_succ_le A C _ _).mp hk)
   simpa only [scEq3005 A P] using And.intro hF.1 hF.2.1
 have h10:=capOtherSegment3530 A P raw q b 10 (by omega) (by decide) (by decide) n T (A.succ start) (A.succ total) ip W F cHead wHead
  hTrace (by rw [h10Row];exact (succ_le_lt A C _ _).mpr hEnd) hip hc hw hState10 h1.1.1 h1.2.1 hOther.2.1.1 hOther.2.1.2
 rw [h10Row] at h10
 exact ⟨hCap.1,hCap.2,capOtherTrans3530 A P _ _ _ _ _ _ _ _ _ _ h1 h10,
   spentFlag3530 A P raw q b hq n T start W F ip total fh hTrace hEnd hip hSize hFH hTape hBase hFlag hTable hFlag8 hFlag10⟩

#print axioms spentEnvelope3530
end ATG.PAResearch.L3530
