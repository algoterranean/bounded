import RunFinal3537
import ReturnEntry3529
import AllPrefix3339
namespace ATG.PAResearch.A3537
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

-- Actual Full BFS ordinals. Outside false,true is unreachable and
-- intentionally aliases true,true: its OPEN row is identical, and no
-- proof uses that alias as the initial frame or final seen=false gate.
def fullInside3537(hit cap:Bool):Nat:=if hit then (if cap then 1271 else 1270) else (if cap then 1269 else 1212)
def fullOutside3537(seen cap:Bool):Nat:=if cap then 1300 else if seen then 1297 else 1199

def FullFinalRows3537(raw:List Bool):Prop:=∀cap,StdVerifyRow3410 raw 2202 12 (fullOutside3537 true cap) 3 2 (if cap then 2202 else 228) 2 1 1

-- All witness bits at the actual final row, not merely at the sealed
-- origin. Exact same-W original candidate echo provides transport.
include P in
theorem witnessTapeEcho3537(q b n T origin r W w width s ip h:A.α)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P q b n T origin W w width)
 (hf:EchoFrame3426 A P q b n T origin r W s ip h):
 WitnessTape3434 A P q b n T r W w width:=by
 have hLeft:=hf.2.2.2 A.zero (zero_le A C _)
 have hRight:=hf.2.2.2 (sc M width) hWidth
 refine ⟨(pairTransport3245 A P W W _ _ _ hLeft.1 hLeft.2).mp hTape.1,
   (pairTransport3245 A P W W _ _ _ hRight.1 hRight.2).mp hTape.2.1,?_⟩
 intro p hp
 have hp':leP A (sc M p) T:=by
   apply le_trans A C _ _ _ _ hWidth
   rw [scEq3005 A P,scEq3005 A P]
   obtain ⟨z,hz⟩:=lt_le A _ _ hp
   exact ⟨z,by rw [succ_add A C,hz]⟩
 have hh:=hf.2.2.2 (sc M p) hp'
 exact ⟨fun hb=>(pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp ((hTape.2.2 p hp).1 hb),
   fun hb=>(pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp ((hTape.2.2 p hp).2 hb)⟩

-- Actual fixed Full positive output release for nonempty genuine input.
-- The caller supplies only a genuine returned-output frame in W, not
-- any later checker state. Independent Val supplies grammar, hits and
-- max width. Paid horizon includes all physical verifier work.
include P in
theorem fullValidRelease3537(raw:List Bool)(F m w width T i ip W:A.α)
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
 ∃r,leP A r (A.succ (A.add (RunEntryTime3529 A P i width ip) (A.mul (N 10) m)))∧
 EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T (sc M i) r W (N 2202) (tokenIp3458 A P m) A.zero∧
 WitnessTape3434 A P (N 2202) (N 12) (A.mul (N 3) m) T r W w width:=by
 let start:=RunEntryTime3529 A P i width ip
 have hEntry:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget)
 obtain ⟨hSealed,hFrame⟩:=returnedVerifierEntry3529 A P raw (A.mul (N 3) m) T i ip W F w width hTrace hSeal hInput hEcho hEntry hWidth hip hTape hSt hIn hHead
 have ht:tokenIp3458 A P A.zero=(M).one:=by unfold tokenIp3458;rw [scEq3005 A P,(C).mul0];exact (oneNum3370 A P).trans (numSucc2973 A P 0) |>.symm
 rw [←ht] at hFrame
 have hGV:GlobalRawVerifier M F w m:=(rawCheck_iff_global3339 A P F w m hF hNon).mp hVal
 obtain ⟨r,hr,hf⟩:=validCandidate3537 A P raw 2202 12 fullInside3537 fullOutside3537 F m w width T (sc M i) start W hGV hW hTrace hMachine hWidth hSealed hFrame hBudget (by decide) hFinal
 exact ⟨r,hr,hf,witnessTapeEcho3537 A P _ _ _ _ _ _ _ _ _ _ _ _ hWidth hSealed hf⟩

#print axioms witnessTapeEcho3537
#print axioms fullValidRelease3537
end ATG.PAResearch.A3537
