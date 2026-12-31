import WidthSegment3514
import StatusNo3514
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3506 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3245 ATG.PAResearch.L3410 ATG.PAResearch.L3434
open ATG.PAResearch.L3418 ATG.PAResearch.L3426 ATG.PAResearch.L3362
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
local notation "J" => num M 3

local notation "K" => num M 2

-- Entire actual exhaustion branch from the last rejected marked word
-- (all n payload bits one) to global NO in n+3 transitions.
include P in
theorem fullExhaust3514(raw:List Bool)(q b:Nat)(hq:28<q)
 (n T start ip W F x:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (sc M (sc M (A.add start n))) T)(hWidth:leP A (sc M n) T)(hip:leP A ip (sc M n))
 (hOnes:∀k,ltP A k n→(M).bit k x)
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x n A.zero ip)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J n) W)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T start n W)
 (hOne:StdCarryOne3506 raw q b)(hQuiet:StdWidthEcho3514 raw q b 22 1)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)
 (hNo:StdStatusNo3514 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M (sc M (sc M (A.add start n)))) (num M (q+1))) W:=by
 let i:=A.add start n
 have hi1:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hEnd)
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi1)
 have hCarry:=carryAll3506 A P raw q b (by omega) n T start ip W F x n n hTrace (lt_le A _ _ hi) hWidth hip
   (le_refl A C _) hOnes hBase hOne
 have hStable:=carryWidthStable3514 A P raw q b (by omega) n T start ip W F x n n hTrace
   (lt_le A _ _ hi) hWidth hip (le_refl A C _) hOnes hBase hHead hOne hQuiet
 have hMeasured:=measuredTransport3514 A P _ _ _ _ _ _ _ hWidth hStable.2 hMeasure
 obtain ⟨hOverflowFrame,hNewWidth,hKeep⟩:=overflowMarker3506 A P raw q b hq n T i ip W F x n hTrace hi hWidth hip hCarry hStable.1 hWidthTable hOverflow
 have hMeasured':=measuredTransport3514 A P _ _ _ _ _ _ _ hWidth hKeep hMeasured
 have hRight:=hCarry.2.2.2.2.1
 have hPair:=hOverflowFrame.2.2.2 (sc M n) hWidth
 have hRight':pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) K (sc M n)) (num M 2):=
   (pairTransport3245 A P W W _ _ _ hPair.1 hPair.2).mp hRight
 have hj:=tapeLt3370 A P 0 (by decide)
 obtain ⟨fh,_,hFH,hu⟩:=((hTrace.shape (sc M i) (lt_le A _ _ hi1)).2.2 (num M 0) (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 obtain ⟨hState,hFlagHead',hFlagWrite⟩:=statusWrite3514 A P raw q b hq n T (sc M i) ip W F fh
   hTrace hi1 hip hWidth hFH hOverflowFrame.1 hOverflowFrame.2.1 hOverflowFrame.2.2.1 hNewWidth ((hu fh hFH).mpr rfl) hMeasured' hRight' hFlag
 exact statusNo3514 A P raw q b (by omega) n T (sc M (sc M i)) W F fh hTrace hEnd hFH hState hFlagHead' hFlagWrite hNo

#print axioms fullExhaust3514
end ATG.PAResearch.L3514
