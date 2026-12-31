import FlagSegment3530
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522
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
local notation "J" => num M 0

-- Paid cap also preserves the actual continuation/exhaustion flag0
-- through each seek, burn and return physical row.
include P in
theorem paidFlag3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L fh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (pivotRow3530 A start L) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hFH:leP A fh T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hTable:StdCapConsume3522 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12):
 FlagZero3530 A P (num M q) (num M b) n T (paidRow3530 A start L) W fh:=by
 have hCap:=paidCap3530 A P raw q b hq n T start W F ip total pred L hTrace hEnd hip hSize hLen hTape hBase hTable
 have hPivotBound:leP A (pivotRow3530 A start L) T:=le_trans A C _ _ _
  (add_ge_left A (pivotRow3530 A start L) L) (lt_le A _ _ hEnd)
 have hSeekBound:leP A (seekRow3530 A start L) T:=le_trans A C _ _ _
  (lt_le A _ _ (lt_self_succ A C _)) hPivotBound
 have hi:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (A.succ start) L) hSeekBound)
 have h1:=flagQuietRow3530 A P raw q b 8 (by omega) n T start W F fh hTrace hi hFH hBase.1 hFlag hFlag8
 have hSt10(k:A.α)(hk:ltP A k (A.succ L)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (A.succ start) k) (num M 10)) W:=by
   obtain ⟨p,_,hf⟩:=capPrefixLeft3530 A P raw q b hq n T start W F ip total (A.succ pred) L k hTrace
    (by simpa only [scEq3005 A P,seekRow3530] using hSeekBound) hip hSize hLen hTape hBase hTable ((lt_succ_le A C _ _).mp hk)
   simpa only [scEq3005 A P] using hf.1
 have hRow:A.add (A.succ start) (A.succ L)=pivotRow3530 A start L:=by rw [(C).addS];rfl
 have h10:=flagQuietSegment3530 A P raw q b 10 (by omega) n T (A.succ start) (A.succ L) W F fh hTrace
  (by rw [hRow];exact hPivotBound) hFH hSt10 (by simpa only [scEq3005 A P] using h1) hFlag10
 rw [hRow] at h10
 have hSt12(k:A.α)(hk:ltP A k (A.succ L)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (pivotRow3530 A start L) k) (num M 12)) W:=by
   obtain ⟨p,_,hf⟩:=capPrefixRight3530 A P raw q b hq n T (pivotRow3530 A start L) W F ip total pred L k hTrace
    (lt_le A _ _ hEnd) hip hSize hLen hCap.2.2.2.1 hCap.2.2.1 hTable ((lt_succ_le A C _ _).mp hk)
   exact hf.1
 have hRow12:A.add (pivotRow3530 A start L) (A.succ L)=paidRow3530 A start L:=by rw [(C).addS];rfl
 have h12:=flagQuietSegment3530 A P raw q b 12 (by omega) n T (pivotRow3530 A start L) (A.succ L) W F fh hTrace
  (by rw [hRow12];exact (succ_le_lt A C _ _).mpr hEnd) hFH hSt12 h10 hFlag12
 simpa only [hRow12] using h12

#print axioms paidFlag3530
end ATG.PAResearch.L3530
