import GrammarWidth3427
import MaxNameExist3427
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

-- All genuine grammatical raw words, with no supplied maximum
-- name or satisfiability assumption. The physical width itself
-- identifies an actual maximum name, unless no literal exists.
include P in
theorem compiledGrammarTotalWidth3427(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A mx m∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) mx W∧
       ((mx=A.zero∧¬(∃name,Name3331 (GlobalRawCode M F m) name))∨
         ∃cap,MaxName3331 (GlobalRawCode M F m) cap∧mx=A.succ cap):=by
  obtain ⟨b',e',hgen⟩:=compiledSemanticWidth A P q b e R hs
  refine ⟨b',e',fun m F hhead hg=>?_⟩
  obtain ⟨hlen,hbit⟩:=rawHeadWidth3427 A P F m hhead
  obtain ⟨W,row,mx,hctx,hrow,hm,hMax,hf⟩:=hgen m F hlen hbit
  refine ⟨W,row,mx,hctx,hrow,hm,hf,?_⟩
  rcases zero_or_succ A C mx with he|⟨z,he⟩
  · exact Or.inl ⟨he,(zeroMaxIffNoName3427 A P F m mx hg hMax).mp he⟩
  · exact Or.inr (positiveMaxName3427 A P F m mx hg hMax (he.symm ▸ succ_pos A C _))

-- This is the conventional nonempty-literal branch; cap is derived
-- from actual run, no maximum or witness hypothesis on the raw input.
include P in
theorem compiledGrammarNonemptyWidth3427(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      (∃name,Name3331 (GlobalRawCode M F m) name)→
      ∃cap W row,MaxName3331 (GlobalRawCode M F m) cap∧
       WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A (A.succ cap) m∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) (A.succ cap) W:=by
  obtain ⟨b',e',hgen⟩:=compiledGrammarTotalWidth3427 A P q b e R hs
  refine ⟨b',e',fun m F hhead hg hn=>?_⟩
  obtain ⟨W,row,mx,hctx,hrow,hm,hf,hcases⟩:=hgen m F hhead hg
  rcases hcases with ⟨_,hn'⟩|⟨cap,hcap,he⟩
  · exact False.elim (hn' hn)
  · subst mx
    exact ⟨cap,W,row,hcap,hctx,hrow,hm,hf⟩

#print axioms compiledGrammarTotalWidth3427
#print axioms compiledGrammarNonemptyWidth3427
end ATG.PAResearch.Z3427
