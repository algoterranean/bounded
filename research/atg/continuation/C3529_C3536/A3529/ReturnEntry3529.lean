import RunSeal3529
import RunInput3529
namespace ATG.PAResearch.A3529
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

noncomputable def RunEntryTime3529(i width ip:A.α):A.α:=sc M (A.add (sc M (A.add (sc M i) width)) ip)

include P in
theorem returnedVerifierEntry3529(raw:List Bool)(n T i ip W F w width:A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hTable:StdRunSeal3529 raw)(hInput:StdInputRun3529 raw 2202 12)(hEcho:StdCandidateWidth3402 raw 2202 12 1197)
 (hPay:leP A (RunEntryTime3529 A P i width ip) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:ReturnedTape3529 A P (num M 2202) (num M 12) n T i W w width)
 (hSt:(M).bit (stateAtI M (num M 2202) (num M 12) n T i (num M 1191)) W)
 (hIn:(M).bit (inputAtI M (num M 2202) (num M 12) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M 2202) (num M 12) n T i J (sc M width)) W):
 WitnessTape3434 A P (num M 2202) (num M 12) n T (sc M i) W w width∧
 EchoFrame3426 A P (num M 2202) (num M 12) n T (sc M i) (RunEntryTime3529 A P i width ip) W (num M 1199) (M).one A.zero:=by
 let mid:=A.add (sc M i) width
 let start:=sc M mid
 have hEnd2:ltP A (A.add start ip) T:=by
  unfold RunEntryTime3529 at hPay
  rw [scEq3005 A P] at hPay
  exact (succ_le_lt A C _ _).mp hPay
 have hEnd:ltP A mid T:=lt_le_trans A C _ _ _ (show ltP A mid start from by unfold start;rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A start ip) (lt_le A _ _ hEnd2))
 obtain ⟨hSealed,hFrame⟩:=returnedRewind3529 A P raw n T i ip W F w width hTrace hTable hEnd hWidth hip hTape hSt hIn hHead
 exact ⟨hSealed,rewindEcho3529 A P raw 2202 12 (by decide) n T (sc M i) start W F ip hTrace hInput hEcho hip hEnd2 hSealed.1 hFrame⟩

#print axioms returnedVerifierEntry3529
end ATG.PAResearch.A3529
