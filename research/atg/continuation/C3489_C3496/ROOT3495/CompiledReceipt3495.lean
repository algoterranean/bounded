import CompiledStart3495
import CoreReceiptTight3487
namespace ATG.PAResearch.ROOT3495
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3487
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3459 ATG.PAResearch.Z3483 ATG.PAResearch.D3428 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Only one explicit budget before the actual trace is constructed.
noncomputable def wholeBudget3495(N cap other:A.α):A.α:=
 A.add (finalBudget3479 A P (grammarSetupBound3443 A P N) (A.mul (nv M 3) N) (A.succ cap) other)
       (tapeCap3479 A P (A.mul (nv M 3) N) (A.succ cap))

include P in
theorem wholeBudgetPays3495(N cap other:A.α):
 leP A (grammarSetupBound3443 A P N) (wholeBudget3495 A P N cap other) ∧
 leP A (tapeCap3479 A P (A.mul (nv M 3) N) (A.succ cap)) (wholeBudget3495 A P N cap other)∧
 leP A (finalBudget3479 A P (grammarSetupBound3443 A P N) (A.mul (nv M 3) N) (A.succ cap) other)
   (wholeBudget3495 A P N cap other):=by
 unfold wholeBudget3495
 refine ⟨?_,add_ge_right A C _ _,add_ge_left A _ _⟩
 apply le_trans A C _ _ _ _ (add_ge_left A _ _)
 unfold finalBudget3479
 exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)

-- Exact residual obligation at finitely paid query calls of the actual
-- compiled W_e. It only requires the genuine original firstRecord and
-- actual return bridge, not a host oracle or externally fixed exponent.
def CoreForInput3495(q0 E0 n T W F cap K₀ base other:A.α):Prop:=
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let mx:=A.succ cap
 ∀r row N U,ltP A r mx →
 GreedyPacket3483 A P q b n T W F cap K₀ base
   (A.add (wrapperCap3479 A P K₀ mx) other) r row N U →
 ∀call B U0,leP A (A.add call other) T →
 UnitWord3459 A P r A.zero B →
 MarkedConcat3443 A P (A.mul (nv M 3) N) (unitLength3459 A P r) U B U0 →
 ClearFrame A P q b n T call (num M 67) (A.succ n) (A.succ mx) mx (A.mul (nv M 3) N) U
   (A.succ r) (unitLength3459 A P r) B r W →
 QuerySlice3443 A P q b n T call mx (A.add (A.mul (nv M 3) N) (unitLength3459 A P r)) W U0 →
 CoreReply3483 A P q0 n T call W F mx (A.mul (nv M 3) N) U B U0 r E0 other

-- One code for all marked legal nonempty SAT queries, constructed from
-- the original actual decision code. Neither target history nor its
-- setup/initial physical row is an input premise. The precise remaining
-- uniform source-core obligation is exposed via CoreForInput3495.
include P in
theorem compiledPositiveReceipt3495(q0 b0 E0 R0 degree:A.α)
 (hsrc:Eval M (fun i=>if i=0 then q0 else b0) (fun i=>if i=0 then E0 else R0) (staticFormula .decision))
 (hsolve:∀z,¬NumericBad A P E0 degree z):
 ∃e',∀F N cap other,
   @RawHead3331 M F N→ltP A A.zero N→GlobalRawGrammar M (GlobalRawCode M F N) N→
   MaxName3331 (GlobalRawCode M F N) cap→NumericSat A P F→
   let q:=wrapQ A P q0
   let b:=(M).length (A.succ q)
   let n:=A.mul N (num M 3)
   let K₀:=A.mul (nv M 3) N
   let base:=grammarSetupBound3443 A P N
   let T:=wholeBudget3495 A P N cap other
   (∀W,WidthCtx A P (wrapParams A P q0 b0 E0 R0) q b n T e' W F→
     Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e' W F) (validNativeTraceFormula .search)→
     CoreForInput3495 A P q0 E0 n T W F cap K₀ base other)→
   ∃Z V w,ltP A A.zero Z∧leP A Z T∧
     feval E (receiptEnv3428 A q b n Z e' V F (A.succ cap) w) positiveSearchReceiptD3428:=by
 obtain ⟨e',hGen⟩:=compiledStart3495 A P q0 b0 E0 R0 hsrc
 refine ⟨e',fun F N cap other hF hN hg hcap hsat=>?_⟩
 dsimp only
 intro hCore
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let n:=A.mul N (num M 3)
 let K₀:=A.mul (nv M 3) N
 let base:=grammarSetupBound3443 A P N
 let T:=wholeBudget3495 A P N cap other
 obtain ⟨hsetup,htape,hbudget⟩:=wholeBudgetPays3495 A P N cap other
 obtain ⟨W,row,hctx,htrace,hrow,hrowT,hmx,hframe⟩:=hGen F N cap T hF hg hcap hsetup
 have hc:=hCore W hctx htrace
 obtain ⟨Z,V,w,hZ,hZT,hrec,_⟩:=actualCoreToPositiveReceiptTight3487 A P
   (wrapParams A P q0 b0 E0 R0) q0 b0 E0 R0 n T e' W F cap K₀ base other degree row N
   hctx htrace hsrc hctx.hBits hctx.hR hsolve htape hbudget hrowT hrow (le_refl A C _)
   hN hF hg hcap hsat hframe hc
 exact ⟨Z,V,w,hZ,hZT,hrec⟩

#print axioms wholeBudgetPays3495
#print axioms compiledPositiveReceipt3495
end ATG.PAResearch.ROOT3495
