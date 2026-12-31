import Seal3522
import LegalCandidate3490
namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.PAResearch.L3458 ATG.PAResearch.L3474 ATG.PAResearch.L3490
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def testEntry3522(i width ip:A.α):A.α:=
 A.succ (A.add (A.succ (A.add (A.succ i) width)) ip)

-- Actual test from state14 on any candidate width and prior input
-- address through its exact old verifier result, for legal nonempty
-- raw formulas. The returned candidate tape remains exact.
include P in
theorem completeTest3522(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i ip W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (num M 3) m))(hFM:(M).bit (A.mul (num M 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) (A.mul (num M 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)(hShort:ShortMachine3490 raw q b inside)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (num M 3) m)))
 (hTape:WitnessTape3434 A P (num M q) (num M b) (A.mul (num M 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) (A.mul (num M 3) m) T origin i W (num M 14) ip (sc M width))
 (hBudget:leP A (A.succ (A.add (testEntry3522 A i width ip) (A.mul (num M 10) m))) T)
 (hq:22<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r ip',∃yes:Bool,leP A r (A.succ (A.add (testEntry3522 A i width ip) (A.mul (num M 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 EchoFrame3426 A P (num M q) (num M b) (A.mul (num M 3) m) T origin r W (num M (if yes then q else 22)) ip'
   (if yes then A.zero else (M).one):=by
 let n:=A.mul (num M 3) m
 let mid:=A.add (sc M i) width
 let start:=sc M mid
 let entry:=testEntry3522 A i width ip
 have hEntry:entry=sc M (A.add start ip):=by
  simp only [entry,testEntry3522,start,mid,scEq3005 A P]
 have hEntryBound:leP A entry T:=le_trans A C _ _ _ (add_ge_left A entry (A.mul (num M 10) m))
  (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget)
 have hEnd2:ltP A (A.add start ip) T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
  (hEntry ▸ hEntryBound)
 have hEnd1:ltP A mid T:=lt_le_trans A C _ _ _ (show ltP A mid start from by change ltP A mid (sc M mid);rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A start ip) (lt_le A _ _ hEnd2))
 have hS:=sealAny3522 A P raw q b (by omega) n T i origin ip W F w width hTrace hEnd1 hWidth hip hTape hBase hSeal
 have hR:=rewindEcho3522 A P raw q b (by omega) n T origin start W F ip hTrace hRewind hEcho hip hEnd2 hTape.1 hS
 have hToken:tokenIp3458 A P A.zero=(M).one:=by
  unfold tokenIp3458
  rw [scEq3005 A P,(C).mul0]
  exact (oneNum3370 A P).trans (numSucc2973 A P 0) |>.symm
 rw [←hEntry,←hOutside,←hToken] at hR
 exact legalCandidate3490 A P raw q b inside outside F m w width T origin entry W hNon hF hFM hGrammar hW hWM hTrace
  hMachine hShort hWidth hTape hR hBudget hq hFinal

#print axioms completeTest3522
end ATG.PAResearch.L3522
