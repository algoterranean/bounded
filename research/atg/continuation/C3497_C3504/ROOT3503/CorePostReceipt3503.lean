import GreedyPost3503
import PaidReceipt3487
namespace ATG.PAResearch.ROOT3503
open ATG.PAResearch.ROOT3487 ATG.PAResearch.A3497
open ATG.PAResearch.Z3483 ATG.PAResearch.D3428 ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C


-- Exact core callback to ordinary historical positive-search receipt.
-- The callback is not a sign oracle: it must extract a genuine original
-- firstRecord and actual physical return frame for the real query in W.
include P in
theorem actualCorePostReceipt3503(ρ:A.Env)(q0 b0 E0 R0 n T e W F cap K₀ base other degree row0 N0:A.α)
 (ctx:WidthCtx A P ρ (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T e W F)
 (hTrace:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
 (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
 (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
 (hsolve:∀z,¬NumericBad A P E0 degree z)
 (hTape:leP A (tapeCap3479 A P K₀ (A.succ cap)) T)
 (hBudget:leP A (finalBudget3479 A P base K₀ (A.succ cap) other) T)
 (hrow:leP A row0 T)(hc:leP A row0 base)(hK:leP A (A.mul (nv M 3) N0) K₀)
 (hN:ltP A A.zero N0)(hF:@RawHead3331 M F N0)
 (hg:GlobalRawGrammar M (GlobalRawCode M F N0) N0)
 (hcap:MaxName3331 (GlobalRawCode M F N0) cap)(hsat:NumericSat A P F)
 (hf:ReboundFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T row0 (num M 13)
   (A.succ n) (A.succ (A.succ cap)) (A.succ cap) (A.mul (nv M 3) N0) F A.zero A.zero W)
 (core:∀r row N U,ltP A r (A.succ cap) →
   GreedyPacket3483 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T W F cap K₀ base
     (A.add (wrapperCap3479 A P K₀ (A.succ cap)) other) r row N U →
   ∀call B U0,leP A (A.add call other) T →
   UnitWord3459 A P r A.zero B →
   MarkedConcat3443 A P (A.mul (nv M 3) N) (unitLength3459 A P r) U B U0 →
   ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T call (num M 67)
     (A.succ n) (A.succ (A.succ cap)) (A.succ cap) (A.mul (nv M 3) N) U
     (A.succ r) (unitLength3459 A P r) B r W →
   QuerySlice3443 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T call
     (A.succ cap) (A.add (A.mul (nv M 3) N) (unitLength3459 A P r)) W U0 →
   CoreReplyPost3497 A P q0 n T call W F (A.succ cap) (A.mul (nv M 3) N) U B U0 r E0 other):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   Arithmetic.feval E (receiptEnv3428 A (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n Z e V F (A.succ cap) w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T Z W V:=by
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let cost:=A.add (wrapperCap3479 A P K₀ (A.succ cap)) other
 have hend:=actualPaidGreedyAllPost3503 A P ρ q0 b0 E0 R0 n T e W F cap K₀ base other degree row0 N0
   ctx hsrc hBits hR hsolve hTape hBudget hrow hc hK hN hF hg hcap hsat hf core
   (A.succ cap) (le_refl A C _)
 exact paidEndReceipt3487 A P ρ q b n T e W F cap N0 K₀ base cost ctx hTrace hF hN hcap hend hBudget

#print axioms actualCorePostReceipt3503
end ATG.PAResearch.ROOT3503
