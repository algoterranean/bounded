import Setup3425
import GrammarTotalWidth3427
namespace ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3431
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.ROOT3423 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual compiled code reaches the sealed query at state13 in the same
-- genuine internal history, now with exact grammatical variable width.
-- No grammar cap, witness or SAT decision is supplied to the compiler.
include P in
theorem compiledGrammarQuery3435(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      let n:=A.mul m (num M 3)
      let B:=paidRow A (A.succ m) (tokenBudget A m)
      let T:=setupTime A B n
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
      leP A row T∧leP A mx m∧
      QFrame A P (wrapQ A P q) b' n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W∧
      ((mx=A.zero∧¬(∃name,Name3331 (GlobalRawCode M F m) name))∨
        ∃cap,MaxName3331 (GlobalRawCode M F m) cap∧mx=A.succ cap):=by
  obtain ⟨b',e',hgen⟩:=compiledSetupQuery A P q b e R hs
  refine ⟨b',e',fun m F hhead hg=>?_⟩
  obtain ⟨hlen,hbit⟩:=rawHeadWidth3427 A P F m hhead
  obtain ⟨W,row,mx,hctx,hrow,hm,hMax,hf⟩:=hgen m F hlen hbit
  refine ⟨W,row,mx,hctx,hrow,hm,hf,?_⟩
  rcases zero_or_succ A C mx with he|⟨z,he⟩
  · exact Or.inl ⟨he,(zeroMaxIffNoName3427 A P F m mx hg hMax).mp he⟩
  · exact Or.inr (positiveMaxName3427 A P F m mx hg hMax (he.symm ▸ succ_pos A C _))

#print axioms compiledGrammarQuery3435
end ATG.PAResearch.Z3435
