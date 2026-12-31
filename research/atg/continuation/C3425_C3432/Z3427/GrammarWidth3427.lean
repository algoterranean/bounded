import GrammarUpper3427
import SemanticWidth3417
namespace ATG.PAResearch.Z3427
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.ROOT3423
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual grammar and existing genuine physical history: final width is
-- exactly one more than maximum zero-based literal name (not merely an upper bound).
include P in
theorem semanticGrammarWidth3427(ρ:A.Env)(m q b n T e W F cap:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))(hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T)
    (hg:GlobalRawGrammar M (GlobalRawCode M F m) m)
    (hcap:MaxName3331 (GlobalRawCode M F m) cap):
    ∃row,leP A row (paidRow A (A.succ m) (tokenBudget A m))∧
      leP A (A.succ cap) m∧MarkedWidthFrame A P q b n T row (sc M n) (A.succ cap) W:=by
  obtain ⟨row,mx,hrow,hm,hMax,hframe⟩:=semanticFullWidth A P ρ m q b n T e W F ctx hWrap hn hT
  have he:mx=A.succ cap:=maxNameExact3427 A P F m cap mx hg hcap hMax
  subst mx
  exact ⟨row,hrow,hm,hframe⟩

include P in
theorem rawHeadWidth3427(F m:A.α)(h:@RawHead3331 M F m):
    (M).length F=sc M (A.mul m (num M 3))∧(M).bit (A.mul m (num M 3)) F:=by
  obtain ⟨hlen,hbit⟩:=h
  change (M).length F=sc M (A.mul (nv M 3) m) at hlen
  change (M).bit (A.mul (nv M 3) m) F at hbit
  rw [numNV3085 A P,mul_comm A C] at hlen hbit
  exact ⟨hlen,hbit⟩

-- Source actual historical decision static code alone; one fixed
-- compiled search code for all internal grammatical raw words with a
-- real maximum name. Genuine history is constructed by prior totality.
include P in
theorem compiledGrammarWidth3427(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F cap,@RawHead3331 M F m→
      GlobalRawGrammar M (GlobalRawCode M F m) m→MaxName3331 (GlobalRawCode M F m) cap→
      ∃W row,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A (A.succ cap) m∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) (A.succ cap) W:=by
  obtain ⟨b',e',hgen⟩:=compiledSemanticWidth A P q b e R hs
  refine ⟨b',e',fun m F cap hhead hg hcap=>?_⟩
  obtain ⟨hlen,hbit⟩:=rawHeadWidth3427 A P F m hhead
  obtain ⟨W,row,mx,hctx,hrow,hm,hMax,hf⟩:=hgen m F hlen hbit
  have he:mx=A.succ cap:=maxNameExact3427 A P F m cap mx hg hcap hMax
  subst mx
  exact ⟨W,row,hctx,hrow,hm,hf⟩

-- Original raw verifier's assignment length uses one additional marker:
-- physical width exactly equals the number of witness bits, not marker.
include P in
theorem verifierGrammarWidth3427(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F a,GlobalRawVerifier M F a m→
      ∃cap W row,MaxName3331 (GlobalRawCode M F m) cap∧
       (M).length a=sc M (A.succ cap)∧(M).bit (A.succ cap) a∧
       WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A (A.succ cap) m∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) (A.succ cap) W:=by
  obtain ⟨b',e',hgen⟩:=compiledGrammarWidth3427 A P q b e R hs
  refine ⟨b',e',fun m F a hv=>?_⟩
  obtain ⟨hhead,hgrammar,cap,hlen,hmark,hcap,hHit⟩:=(@verifier_split3331 M F a m).mp hv
  obtain ⟨W,row,hctx,hrow,hm,hframe⟩:=hgen m F cap hhead hgrammar hcap
  change (M).length a=sc M (sc M cap) at hlen
  change (M).bit (sc M cap) a at hmark
  rw [scEq3005 A P cap] at hlen hmark
  exact ⟨cap,W,row,hcap,hlen,hmark,hctx,hrow,hm,hframe⟩

#print axioms semanticGrammarWidth3427
#print axioms rawHeadWidth3427
#print axioms compiledGrammarWidth3427
#print axioms verifierGrammarWidth3427
end ATG.PAResearch.Z3427
