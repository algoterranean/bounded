import SelectedReply3497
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
open ATG.PAResearch.Z3499

noncomputable def endCap3497(elapsed cols raw:A.α):A.α:=
 A.add (A.add elapsed (num M 2)) (A.add (A.succ (A.add (A.mul (num M 15) cols) (A.mul (num M 15) cols))) (A.succ (A.succ raw)))
include P in
theorem finishCapBound3497(elapsed cols K len emax cmax rawmax:A.α)
 (he:leP A elapsed emax)(hc:leP A cols cmax)(hr:leP A (A.add K len) rawmax):
 leP A (finishBudget3497 A P elapsed cols K len) (endCap3497 A P emax cmax rawmax):=by
 unfold finishBudget3497 endCap3497
 have hn:=mul_mono_left A C _ _ (num M 15) hc
 exact addMono3479 A P _ _ _ _
   (addMono3479 A P _ _ _ _ he (L2525.le_refl A C _))
   (addMono3479 A P _ _ _ _ (ATG.PAResearch.A3417.succMono A P _ _ (addMono3479 A P _ _ _ _ hn hn))
      (ATG.PAResearch.A3417.succMono A P _ _ (ATG.PAResearch.A3417.succMono A P _ _ hr)))
#print axioms finishCapBound3497
end ATG.PAResearch.A3497
