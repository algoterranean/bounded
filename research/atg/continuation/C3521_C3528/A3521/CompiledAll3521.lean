import PASearch3519
import EmptyReceipt3521
import StartAll3521
namespace ATG.PAResearch.A3521
open ATG.PAResearch.ROOT3519 ATG.PAResearch.ROOT3487 ATG.PAResearch.Z3339 ATG.PAResearch.Z3347
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.L3321 ATG.PAResearch.L3277 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3511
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

include P in
theorem compiledAll3521(q0 b0 E0 R0 degree:A.α)
 (hsrc:Static3229 A P q0 b0 E0 R0)
 (hsolve:∀z,¬NumericBad A P E0 degree z):
 ∃e',∀F N,
   @RawHead3331 M F N→GlobalRawGrammar M (GlobalRawCode M F N) N→NumericSat A P F→
   let q:=wrapQ A P q0
   let b:=(M).length (A.succ q)
   let n:=A.mul (nv M 3) N
   ∃width Z V w,ltP A A.zero Z∧leP A Z (pw (A.add n (num M 2)) (wholeExponent3519 A P degree))∧
     feval E (receiptEnv3428 A q b n Z e' V F width w) positiveSearchReceiptD3428:=by
 obtain ⟨e',hGen⟩:=compiledStartAll3521 A P q0 b0 E0 R0 hsrc
 refine ⟨e',fun F N hF hg hsat=>?_⟩
 dsimp only
 rcases zero_or_pos A C N with hzero|hN
 · subst N
   let T:=num M 256
   have hsetup:leP A (grammarSetupBound3443 A P A.zero) T:=by
     have hh:=setupCost3519 A P A.zero A.zero (oneA A) (zero_le A C _) (zero_le A C _) (le_refl A C _) (by rw [mul_comm A C,(C).mul0])
     rw [show oneA A=A.succ A.zero from rfl,mul_one A C,mul_one A C] at hh
     exact le_trans A C _ _ _ hh (numMono2965 A P 18 256 (by decide))
   obtain ⟨W,row,mx,hctx,htrace,hrow,hrowT,hmx,hcases,hframe⟩:=hGen F A.zero T hF hg hsetup
   have hm:mx=A.zero:=le_antisymm A C _ _ hmx (zero_le A C _)
   subst mx
   have hn:A.mul A.zero (num M 3)=A.zero:=by rw [mul_comm A C,(C).mul0]
   have hz:A.mul (nv M 3) A.zero=A.zero:=(C).mul0 _
   rw [hn] at hctx htrace hframe
   rw [hz] at hframe
   obtain ⟨Z,V,hpos,hZT,hrec⟩:=emptyFrameReceipt3521 A P (wrapParams A P q0 b0 E0 R0) _ _ _ row e' W F hctx htrace hF hframe (emptySetupPay3521 A P row hrow)
   rw [hz,zero_add A C]
   refine ⟨A.zero,Z,V,F,hpos,?_,hrec⟩
   apply le_trans A C _ _ _ hZT
   unfold T
   rw [←show pw (num M 2) (num M 8)=num M 256 from twoPowNumeral3511 A P 8]
   apply powerExpMono3321 A P
   · rw [show oneA A=num M 1 from (zero_add A C _).symm]
     exact numMono2965 A P 1 2 (by decide)
   · unfold wholeExponent3519;exact add_ge_left A _ _
 · obtain ⟨w,hw⟩:=hsat
   obtain ⟨_,_,cap,hc⟩:=(@verifier_split3331 M F w N).mp ((rawCheck_iff_global3339 A P F w N hF hN).mp hw)
   have hcap:=hc.2.2.1
   have provider:=actualProvider3519 A P
   let q:=wrapQ A P q0
   let b:=(M).length (A.succ q)
   let n:=A.mul (nv M 3) N
   let base:=grammarSetupBound3443 A P N
   let other:=wholeOther3519 A P N cap degree
   let T:=wholeBudget3495 A P N cap other
   obtain ⟨hsetup,htape,hbudget⟩:=wholeBudgetPays3495 A P N cap other
   obtain ⟨W,row,mx,hctx,htrace,hrow,hrowT,hmx,hcases,hframe⟩:=hGen F N T hF hg hsetup
   have hEqual:mx=A.succ cap:=by
    rcases hcases with ⟨_,hnone⟩|⟨cap',hc',he⟩
    · exact False.elim (hnone ⟨cap,hcap.2⟩)
    · have hh:cap'=cap:=le_antisymm A C _ _ (hcap.1 _ hc'.2) (hc'.1 _ hcap.2)
      rw [hh] at he;exact he
   subst mx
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
    hN hF hg hcap ⟨w,hw⟩ hframe hc
   have hT:=wholeBudgetPolynomial3519 A P N cap degree hmx
   exact ⟨A.succ cap,Z,V,w,hZ,le_trans A C _ _ _ hZT hT,hrec⟩

include P in
theorem PAtoAllSearch3521(ρ:A.Env)(hD:feval A ρ PA_TDec):
 ∃q b e d,leP A (oneA A) d∧∀F,
  NumericSat A P F→∃N width Z V w,
   @RawHead3331 M F N∧GlobalRawGrammar M (GlobalRawCode M F N) N∧ltP A A.zero Z∧
   leP A Z (pw (A.add (A.mul (nv M 3) N) (num M 2)) d)∧
   feval E (receiptEnv3428 A q b (A.mul (nv M 3) N) Z e V F width w) positiveSearchReceiptD3428:=by
 obtain ⟨src,degree,_,hvalid,hsolve⟩:=(numericD_exact A P ρ).mp hD
 obtain ⟨q0,b0,R0,hsrc⟩:=(validStatic3277 A P src).mp hvalid
 obtain ⟨e,hE⟩:=compiledAll3521 A P q0 b0 src R0 degree hsrc hsolve
 refine ⟨wrapQ A P q0,(M).length (A.succ (wrapQ A P q0)),e,wholeExponent3519 A P degree,?_,?_⟩
 · unfold wholeExponent3519
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 8 (by decide)) (add_ge_left A _ _)
 · intro F hsat
   obtain ⟨N,hl,hm,hg⟩:=sat_raw_valid3347 A P F hsat
   obtain ⟨width,Z,V,w,hZ,hpaid,hrec⟩:=hE F N ⟨hl,hm⟩ hg hsat
   exact ⟨N,width,Z,V,w,⟨hl,hm⟩,hg,hZ,hpaid,hrec⟩

#print axioms compiledAll3521
#print axioms PAtoAllSearch3521
end ATG.PAResearch.A3521
