import GreedyAll3483
import QueryReturn3481
namespace ATG.PAResearch.Z3483
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.PAResearch.A3481 ATG.PAResearch.D3452
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


-- The source cleanup/query-rewind may end at an arbitrary physical query
-- position. It suffices to couple the genuine original firstRecord
-- to this exact signed qrew state; no prepared state24/marker assumption.
include P in
theorem coreReplyFromQrew3483(q0 b0 E0 R0 n T call spent e W F mx K U B U0 r other L q' b' n' t Z:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)
 (hr:leP A (A.succ r) mx)(hout:leP A r T)
 (hL:leP A L (A.add K (unitLength3459 A P r)))
 (hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hrec:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans))
 (hEnd:leP A (A.succ (A.add (A.add call spent) L)) T)
 (hb:leP A (A.add spent (A.add L (if ans then oneA A else A.succ (flipElapsed3479 A P K (A.succ r))))) other)
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add call spent)
  (qrewState3481 A P q0 (if ans then 0 else 1)) (A.succ n) (A.add (A.succ mx) L)
  mx K U (A.succ r) (unitLength3459 A P r) B r W):
 CoreReply3483 A P q0 n T call W F mx K U B U0 r E0 other:=by
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let elapsed:=A.add spent L
 let mark:=A.add call elapsed
 have hm:mark=A.add (A.add call spent) L:=by dsimp [mark,elapsed];rw [add_assoc A C]
 have hmark:leP A mark T:=by rw [hm];exact lt_le A _ _ ((succ_le_lt A C _ _).mp hEnd)
 cases ans
 · simp only [Bool.false_eq_true,if_false] at hf hb
   have hh:=actualQrewReturn3481 A P q0 b0 E0 R0 n T (A.add call spent) e W F mx K U (A.succ r)
     (unitLength3459 A P r) B r L 1 ctx (by decide) hEnd hout hr hL hf
   refine ⟨A.succ elapsed,q',b',n',t,Z,false,hrec,?_,?_⟩
   · change leP A (A.add (A.succ (A.add spent L)) (flipElapsed3479 A P K (A.succ r))) other
     rw [succ_add A C,add_assoc A C,←(C).addS,←(C).addS]
     exact hb
   · change ClearFrame A P q b n T (A.add call (A.succ elapsed)) (num M 24) (A.succ n) (A.succ mx)
       mx K U (A.succ r) (unitLength3459 A P r) B r W
     rw [(C).addS]; change ClearFrame A P q b n T (A.succ mark) _ _ _ _ _ _ _ _ _ _ _; rw [hm]
     exact hh.1
 · simp only [if_true] at hf hb
   have hh:=qrewMarkerFrame3481 A P q0 b0 E0 R0 n T (A.add call spent) e W F mx K U (A.succ r)
     (unitLength3459 A P r) B r L 0 ctx (by decide) (hm ▸ hmark) hout hr hL hf
   refine ⟨elapsed,q',b',n',t,Z,true,hrec,?_,?_⟩
   · change leP A (A.succ (A.add spent L)) other
     have hOne:A.add L (oneA A)=A.succ L:=by change A.add L (A.succ A.zero)=_;rw [(C).addS,(C).add0]
     rw [hOne,(C).addS] at hb;exact hb
   · change ReboundFrame A P q b n T mark _ (A.succ n) (A.succ mx) mx
       (A.add K (unitLength3459 A P r)) U0 (A.succ r) r W
     rw [hm]
     exact (rebindClearFrame3455 A P q b n T (A.add (A.add call spent) L) (qrewState3481 A P q0 0)
       (A.succ n) (A.succ mx) mx K U (A.succ r) (unitLength3459 A P r) B U0 r W hr
       hcat.2.2.1 hcat.2.2.2).mp hh

#print axioms coreReplyFromQrew3483
end ATG.PAResearch.Z3483
