import CapEnvelope3530
import CompleteTest3522
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522 ATG.PAResearch.L3514 ATG.PAResearch.L3434 ATG.PAResearch.L3426 ATG.PAResearch.L3410 ATG.PAResearch.L3458 ATG.PAResearch.L3474 ATG.PAResearch.L3490 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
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

-- Actual paid test from state8 on an arbitrary candidate and actual
-- nonzero remaining cap. No hypothetical seal frame: it is derived.
include P in
theorem paidTest3530(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T start ip W total pred L:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (num M 3) m))(hFM:(M).bit (A.mul (num M 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) (A.mul (num M 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)(hShort:ShortMachine3490 raw q b inside)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (num M 3) m)))
 (hTape:WitnessTape3434 A P (num M q) (num M b) (A.mul (num M 3) m) T start W w width)
 (hCHead:(M).bit (headAtI M (num M q) (num M b) (A.mul (num M 3) m) T start K (sc M width)) W)
 (hWHead:(M).bit (headAtI M (num M q) (num M b) (A.mul (num M 3) m) T start V width) W)
 (hMeasured:Measured3394 A P (num M q) (num M b) (A.mul (num M 3) m) T start (A.mul (num M 3) m) W)
 (hMeasureBound:leP A (sc M (A.mul (num M 3) m)) T)
 (hSize:leP A (sc M total) T)(hLen:A.add L (A.succ pred)=total)
 (hCapTape:CapTape3522 A P (num M q) (num M b) (A.mul (num M 3) m) T start W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) (A.mul (num M 3) m) T start start W (num M 8) ip (sc M total))
 (hCapEnd:ltP A (A.add (pivotRow3530 A start L) L) T)
 (hBudget:leP A (A.succ (A.add (testEntry3522 A (paidRow3530 A start L) width ip) (A.mul (num M 10) m))) T)
 (hq:22<q)(hOutside:outside false false=20)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 CapTape3522 A P (num M q) (num M b) (A.mul (num M 3) m) T (paidRow3530 A start L) W total pred∧
 Measured3394 A P (num M q) (num M b) (A.mul (num M 3) m) T (paidRow3530 A start L) (A.mul (num M 3) m) W∧
 (M).bit (headAtI M (num M q) (num M b) (A.mul (num M 3) m) T (paidRow3530 A start L) V width) W∧
 ∃r ip',∃yes:Bool,leP A r (A.succ (A.add (testEntry3522 A (paidRow3530 A start L) width ip) (A.mul (num M 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 EchoFrame3426 A P (num M q) (num M b) (A.mul (num M 3) m) T start r W (num M (if yes then q else 22)) ip'
   (if yes then A.zero else (M).one):=by
 let n:=A.mul (num M 3) m
 have hw:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 have hCap:=paidCap3530 A P raw q b (by omega) n T start W F ip total pred L
  hTrace hCapEnd hip hSize hLen hCapTape hBase hCapTable
 have hEnvelope:=paidOther3530 A P raw q b (by omega) n T start W F ip total pred L (sc M width) width
  hTrace hCapEnd hip hSize hWidth hw hLen hCapTape hBase hCHead hWHead hCapTable hOther
 have hMeas:=measuredTransport3514 A P _ _ _ _ _ _ _ hMeasureBound hEnvelope.2.2 hMeasured
 have hSealFrame:EchoFrame3426 A P (num M q) (num M b) n T start (paidRow3530 A start L) W (num M 14) ip (sc M width):=
  ⟨hCap.2.2.2.2.1.1,hCap.2.2.2.2.1.2.1,hEnvelope.1.1,hEnvelope.1.2⟩
 exact ⟨hCap.2.2.2.2.2,hMeas,hEnvelope.2.1,
   completeTest3522 A P raw q b inside outside F m w width T start (paidRow3530 A start L) ip W
    hNon hF hFM hGrammar hW hWM hTrace hMachine hShort hWidth hip hTape hSealFrame hBudget hq hOutside hSeal hRewind hEcho hFinal⟩

#print axioms paidTest3530
end ATG.PAResearch.L3530
