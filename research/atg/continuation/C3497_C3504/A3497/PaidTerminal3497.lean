import EntryReturn3497
namespace ATG.PAResearch.A3497
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

open ATG.PAResearch.Z3475 ATG.PAResearch.Z3483 ATG.PAResearch.A3481 ATG.PAResearch.A3489 ATG.PAResearch.D3452

open ATG.PAResearch.D3468

variable(D:CleanData3489 A P)
def coreSpent3497(elapsed L h:A.α):A.α:=A.add elapsed (cleanupElapsed3497 A L h)
include P in
theorem cleanupCostBound3497(elapsed L h u:A.α)(hb:leP A h (A.succ u)):
 leP A (coreSpent3497 A elapsed L h) (A.add elapsed (A.add (A.succ (A.add L L)) (A.succ (A.succ u)))):=by
 unfold coreSpent3497 cleanupElapsed3497
 apply add_mono_left A C
 apply add_mono_left A C
 exact ATG.PAResearch.A3417.succMono A P _ _ hb

-- A terminal-entry packet in the original source history: all grid
-- information is genuine from the last source row, with literal raw
-- length K+a; the side flag records the source's actual final input
-- position. The return requires only this paid actual entry, not an
-- assumed core reply.
include P in
theorem terminalEntryReply3497(call elapsed h cols U0 other t Z:A.α)(ans:Bool)
 (hrec:Eval M (stepEnvI M D.q0 D.b0 (A.add D.K D.a) t A.zero A.zero) (stringsI M D.E0 Z U0) (firstRecord ans))
 (hg:GridMatches3452 A P D.q0 D.b0 (A.add D.K D.a) t t Z cols D.V)
 (hsg:D.sg=(if ans then 0 else 1))
 (hro:D.r=A.succ D.out)(ha:D.a=unitLength3459 A P D.out)
 (hcat:MarkedConcat3443 A P D.K D.a D.U D.B U0)(hr:leP A D.r D.mx)
 (hSide:VirtualSide3444 A (A.add D.K D.a) h D.side.val)
 (hphys:D.h=A.add (A.succ D.mx) h)
 (hf:FindFrame3489 A P D (A.add call elapsed) (A.succ A.zero))
 (hend:leP A (A.add call (coreSpent3497 A elapsed (A.mul (num M 15) cols) h)) D.T)
 (hcost:if ans then leP A (coreSpent3497 A elapsed (A.mul (num M 15) cols) h) other else
   leP A (A.add (coreSpent3497 A elapsed (A.mul (num M 15) cols) h)
      (flipElapsed3479 A P D.K (A.succ D.out))) other):
 CoreReplyPost3497 A P D.q0 D.n D.T call D.W D.F D.mx D.K D.U D.B U0 D.out D.E0 other:=by
 unfold coreSpent3497 at hend hcost
 rw [←add_assoc A C] at hend
 obtain ⟨hret,_⟩:=matchedEntryReturn3497 A P D (A.add call elapsed) h D.q0 D.b0 (A.add D.K D.a) t t Z cols hg hSide hphys hf hend hr
 rw [add_assoc A C,hro,ha,hsg] at hret
 rw [hro] at hr
 rw [ha] at hcat
 exact postReplyFromReturn3497 A P D.q0 D.n D.T call D.W D.F D.mx D.K D.U D.B U0 D.out D.E0 other _
    D.q0 D.b0 (A.add D.K D.a) t Z ans hrec hr hcat hcost hret

-- Same bridge with a uniform maximal query-head budget instead of the
-- exact final relative cursor, for the parent's global potential.
include P in
theorem entryUniformCost3497(call elapsed L h U T other flip:A.α)(ans:Bool)
 (hh:leP A h (A.succ U))
 (hEnd:leP A (A.add call (A.add elapsed (A.add (A.succ (A.add L L)) (A.succ (A.succ U))))) T)
 (hCost:if ans then leP A (A.add elapsed (A.add (A.succ (A.add L L)) (A.succ (A.succ U)))) other else
   leP A (A.add (A.add elapsed (A.add (A.succ (A.add L L)) (A.succ (A.succ U)))) flip) other):
 leP A (A.add call (coreSpent3497 A elapsed L h)) T ∧
 (if ans then leP A (coreSpent3497 A elapsed L h) other else leP A (A.add (coreSpent3497 A elapsed L h) flip) other):=by
 have hbound:=cleanupCostBound3497 A P elapsed L h U hh
 refine ⟨le_trans A C _ _ _ (add_mono_left A C _ _ call hbound) hEnd,?_⟩
 cases ans
 · exact L2525.le_trans A C _ _ _ (addMono3479 A P _ _ _ _ hbound (L2525.le_refl A C _)) hCost
 · exact L2525.le_trans A C _ _ _ hbound hCost
#print axioms cleanupCostBound3497
#print axioms terminalEntryReply3497
#print axioms entryUniformCost3497
end ATG.PAResearch.A3497
