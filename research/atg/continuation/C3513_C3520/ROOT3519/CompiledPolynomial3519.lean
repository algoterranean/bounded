import WholePolynomial3519
import CompiledPostReceipt3503
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.L3321 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3511
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3483
open ATG.PAResearch.ROOT3503 ATG.PAResearch.ROOT3495 ATG.PAResearch.A3497 ATG.PAResearch.D3452
open ATG.PAResearch.A3409 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3431 ATG.PAResearch.D3428
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "pw" => powRun A P

-- Sole actual physical provider target. All arithmetic and semantic
-- selection of the source firstRecord are discharged separately below.
def WholeProvider3519:Prop:=
 ∀q b E0 R0 n T call e W F mx K U r B U0 t Z other,∀ans:Bool,
 CoreCtx3452 A P q b E0 R0 n T e W F →
 Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) t A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans) →
 MarkedConcat3443 A P K (unitLength3459 A P r) U B U0 →
 leP A (A.succ r) mx → leP A r T →
 ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T call (num M 67) (A.succ n)
   (A.succ mx) mx K U (A.succ r) (unitLength3459 A P r) B r W →
 leP A (A.add call (callReserve3511 A P t (A.add K (unitLength3459 A P r)))) T →
 leP A (A.add (callReserve3511 A P t (A.add K (unitLength3459 A P r)))
    (flipElapsed3479 A P K (A.succ r))) other →
 CoreReplyPost3497 A P q n T call W F mx K U B U0 r E0 other

include P in
theorem autoCore3519(q b E0 R0 degree n T e W F cap base:A.α)
 (ctx:CoreCtx3452 A P q b E0 R0 n T e W F)
 (hsolve:∀z,¬NumericBad A P E0 degree z)
 (hmx:leP A (A.succ cap) n)(provider:WholeProvider3519 A P):
 CorePostForInput3503 A P q E0 n T W F cap n base (other3519 A P n (A.succ cap) degree):=by
 intro r row N U hr hp call B U0 hPay hB hcat hframe hslice
 have hk:=hp.2.2.2.1
 obtain ⟨t,Z,ans,hrec,hcost,hans⟩:=sourceForGreedy3519 A P q b E0 R0 degree n (A.succ cap) N U r B U0 ctx.source hsolve hmx hr hk hcat
 have hPay':=callReserveFits3519 A P call T t (A.add (A.mul (nv M 3) N) (unitLength3459 A P r)) (A.mul (nv M 3) N) r _ hPay hcost
 exact provider q b E0 R0 n T call e W F (A.succ cap) (A.mul (nv M 3) N) U r B U0 t Z _ ans ctx hrec hcat
   ((succ_le_lt A C _ _).mpr hr) hp.2.1 hframe hPay' hcost

-- One actual code and one internal exponent, uniform over all nonempty
-- legal satisfiable formulas with an attained maximum name. This theorem
-- entails the original literal positive-search receipt, rather than a
-- host evaluator. Provisional dependency is the named WholeProvider only.
include P in
theorem compiledPolynomial3519(q0 b0 E0 R0 degree:A.α)
 (hsrc:Static3229 A P q0 b0 E0 R0)
 (hsolve:∀z,¬NumericBad A P E0 degree z)
 (provider:WholeProvider3519 A P):
 ∃e',∀F N cap,
   @RawHead3331 M F N→ltP A A.zero N→GlobalRawGrammar M (GlobalRawCode M F N) N→
   MaxName3331 (GlobalRawCode M F N) cap→NumericSat A P F→
   let q:=wrapQ A P q0
   let b:=(M).length (A.succ q)
   let n:=A.mul (nv M 3) N
   ∃Z V w,ltP A A.zero Z∧leP A Z (pw (A.add n (num M 2)) (wholeExponent3519 A P degree))∧
     feval E (receiptEnv3428 A q b n Z e' V F (A.succ cap) w) positiveSearchReceiptD3428:=by
 obtain ⟨e',hGen⟩:=compiledStart3495 A P q0 b0 E0 R0 hsrc
 refine ⟨e',fun F N cap hF hN hg hcap hsat=>?_⟩
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let n:=A.mul (nv M 3) N
 let base:=grammarSetupBound3443 A P N
 let other:=wholeOther3519 A P N cap degree
 let T:=wholeBudget3495 A P N cap other
 obtain ⟨hsetup,htape,hbudget⟩:=wholeBudgetPays3495 A P N cap other
 obtain ⟨W,row,hctx,htrace,hrow,hrowT,hmx,hframe⟩:=hGen F N cap T hF hg hcap hsetup
 have hn:A.mul N (num M 3)=n:=by unfold n;rw [numNV3085 A P,mul_comm A C]
 rw [hn] at hctx htrace hframe
 have hnN:leP A N n:=by
   rw [←hn]
   have hh:=mul_mono_left A C (num M 1) (num M 3) N (numMono2965 A P 1 3 (by decide))
   rw [show num M 1=oneA A from zero_add A C _,show oneA A=A.succ A.zero from rfl,mul_one A C] at hh
   exact hh
 have hCore:CoreCtx3452 A P q0 b0 E0 R0 n T e' W F:=⟨hsrc,hctx.hBits,hctx.hR,hctx.hBody⟩
 have hc:=autoCore3519 A P q0 b0 E0 R0 degree n T e' W F cap base hCore hsolve (le_trans A C _ _ _ hmx hnN) provider
 obtain ⟨Z,V,w,hZ,hZT,hrec,_⟩:=actualCorePostReceipt3503 A P
   (wrapParams A P q0 b0 E0 R0) q0 b0 E0 R0 n T e' W F cap n base other degree row N
   hctx htrace hsrc hctx.hBits hctx.hR hsolve htape hbudget hrowT hrow (le_refl A C _)
   hN hF hg hcap hsat hframe hc
 have hT:=wholeBudgetPolynomial3519 A P N cap degree hmx
 exact ⟨Z,V,w,hZ,le_trans A C _ _ _ hZT hT,hrec⟩

#print axioms autoCore3519
#print axioms compiledPolynomial3519
end ATG.PAResearch.ROOT3519
