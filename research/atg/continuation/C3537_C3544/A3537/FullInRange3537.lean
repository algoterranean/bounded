import FullRelease3537
import RunInRange3537
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3458 ATG.PAResearch.Z3339 ATG.PAResearch.A3529
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "J" => num M 2

include P in
theorem fullInRangeRelease3537(raw:List Bool)(F m w width T i ip W:A.α)
 (hF:@RawHead3331 M F m)(hNon:ltP A A.zero m)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)(hNames:WidthBound3482 A P F m width)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hSeal:StdRunSeal3529 raw)(hInput:StdInputRun3529 raw 2202 12)(hEcho:StdCandidateWidth3402 raw 2202 12 1197)
 (hMachine:OuterMachine3537 raw 2202 12 fullInside3537 fullOutside3537)(hFinal:FullFinalRows3537 raw)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (N 3) m)))
 (hTape:ReturnedTape3529 A P (N 2202) (N 12) (A.mul (N 3) m) T i W w width)
 (hSt:(M).bit (stateAtI M (N 2202) (N 12) (A.mul (N 3) m) T i (N 1191)) W)
 (hIn:(M).bit (inputAtI M (N 2202) (N 12) (A.mul (N 3) m) T i ip) W)
 (hHead:(M).bit (headAtI M (N 2202) (N 12) (A.mul (N 3) m) T i J (sc M width)) W)
 (hBudget:leP A (A.succ (A.add (RunEntryTime3529 A P i width ip) (A.mul (N 10) m))) T):
 ∃r ip',∃yes:Bool,leP A r (A.succ (A.add (RunEntryTime3529 A P i width ip) (A.mul (N 10) m)))∧
 (yes=true↔Check A P rawCheckD (rawEnv A F w))∧
 EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T (sc M i) r W (N (if yes then 2202 else 228)) ip' A.zero∧
 WitnessTape3434 A P (N 2202) (N 12) (A.mul (N 3) m) T r W w width:=by
 let start:=RunEntryTime3529 A P i width ip
 have hEntry:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget)
 obtain ⟨hSealed,hFrame⟩:=returnedVerifierEntry3529 A P raw (A.mul (N 3) m) T i ip W F w width hTrace hSeal hInput hEcho hEntry hWidth hip hTape hSt hIn hHead
 have ht:tokenIp3458 A P A.zero=(M).one:=by unfold tokenIp3458;rw [scEq3005 A P,(C).mul0];exact (oneNum3370 A P).trans (numSucc2973 A P 0) |>.symm
 rw [←ht] at hFrame
 have hF' : (M).length F=sc M (A.mul (N 3) m):=by
   have hh:=hF.1;rw [numNV3085 A P] at hh;exact hh
 have hFM:(M).bit (A.mul (N 3) m) F:=by
   have hh:=hF.2;rw [numNV3085 A P] at hh;exact hh
 obtain ⟨r,ip',yes,hr,hyes,hf⟩:=inRangeCandidate3537 A P raw 2202 12 fullInside3537 fullOutside3537 F m w width T (sc M i) start W
   (fun he=>not_lt_zero A C _ (he ▸ hNon)) hF' hFM hGrammar hW hWM hNames hTrace hMachine hWidth hSealed hFrame hBudget (by decide) hFinal
 exact ⟨r,ip',yes,hr,hyes.trans ((rawCheck_iff_global3339 A P F w m hF hNon).symm),hf,
   witnessTapeEcho3537 A P _ _ _ _ _ _ _ _ _ _ _ _ hWidth hSealed hf⟩

#print axioms fullInRangeRelease3537
end ATG.PAResearch.A3537
