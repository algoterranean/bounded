import FirstYes3543
import FullRelease3537
namespace ATG.PAResearch.ROOT3543
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3458 ATG.PAResearch.Z3339 ATG.PAResearch.A3529 ATG.PAResearch.A3537 ATG.PAResearch.L3321
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "J" => num M 2

-- A genuine valid returned nonempty witness in fixed Full now yields
-- the actual earliest positive firstRecord, within the paid bound.
-- Physical stage admission, loader execution and global frame
-- production are deliberately not assumed to have been proved.
include P in
theorem fullValidReceipt3543(raw:List Bool)(F m w width T i ip W:A.α)
 (hF:@RawHead3331 M F m)(hNon:ltP A A.zero m)(hVal:Check A P rawCheckD (rawEnv A F w))
 (hW:(M).length w=sc M width)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hSeal:StdRunSeal3529 raw)(hInput:StdInputRun3529 raw 2202 12)(hEcho:StdCandidateWidth3402 raw 2202 12 1197)
 (hMachine:OuterMachine3537 raw 2202 12 fullInside3537 fullOutside3537)(hFinal:FullFinalRows3537 raw)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (N 3) m)))
 (hTape:ReturnedTape3529 A P (N 2202) (N 12) (A.mul (N 3) m) T i W w width)
 (hSt:(M).bit (stateAtI M (N 2202) (N 12) (A.mul (N 3) m) T i (N 1191)) W)
 (hIn:(M).bit (inputAtI M (N 2202) (N 12) (A.mul (N 3) m) T i ip) W)
 (hHead:(M).bit (headAtI M (N 2202) (N 12) (A.mul (N 3) m) T i J (sc M width)) W)
 (hBudget:leP A (A.succ (A.add (RunEntryTime3529 A P i width ip) (A.mul (N 10) m))) T):
 RawTerminal3321 A P true (embedWord2973 A raw) F
    (A.succ (A.add (RunEntryTime3529 A P i width ip) (A.mul (N 10) m))):=by
 obtain ⟨r,hr,hfr,_⟩:=fullValidRelease3537 A P raw F m w width T i ip W hF hNon hVal hW hTrace
   hSeal hInput hEcho hMachine hFinal hWidth hip hTape hSt hIn hHead hBudget
 have ht:=rawYesFromFlag3543 A P _ _ _ _ _ _ _ r hTrace (le_trans A C _ _ _ hr hBudget) hfr.1
 exact rawCapMono3321 A P _ _ r _ true ht hr
#print axioms fullValidReceipt3543
end ATG.PAResearch.ROOT3543
