import GrammarTape3435
namespace ATG.PAResearch.Z3435
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The exact historical query-ready state on the same genuine finite
-- search history, including the current physical input/work reads.
structure GrammarQueryReady3435(q b n T row mx F W:A.α):Prop where
  frame:QFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W
  tape:GrammarTape3435 A P q b n T row mx F W
  read:inputSymbolI M n (A.succ n) (num M 3) F∧
    sRead M q b n T row (num M 0) (num M 0) W∧sRead M q b n T row (num M 1) (num M 2) W

include P in
theorem compiledGrammarReady3435(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      let n:=A.mul m (num M 3)
      let B:=paidRow A (A.succ m) (tokenBudget A m)
      let T:=setupTime A B n
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
      leP A row T∧leP A mx m∧
      GrammarQueryReady3435 A P (wrapQ A P q) b' n T row mx F W∧
      ((mx=A.zero∧¬(∃name,Name3331 (GlobalRawCode M F m) name))∨
        ∃cap,MaxName3331 (GlobalRawCode M F m) cap∧mx=A.succ cap):=by
  obtain ⟨b',e',hgen⟩:=compiledGrammarQuery3435 A P q b e R hs
  refine ⟨b',e',fun m F hhead hg=>?_⟩
  obtain ⟨W,row,mx,hctx,hrow,hm,hf,hwidth⟩:=hgen m F hhead hg
  have hp:=queryTapePay3435 A P m mx (A.mul m (num M 3)) hm
  have htape:=actualGrammarTape3435 A P _ _ _ _ _ _ _ _ hf hp
  have hread:=actualState13Read3435 A P _ _ _ _ _ _ _ _ hf htape
  exact ⟨W,row,mx,hctx,hrow,hm,⟨hf,htape,hread⟩,hwidth⟩

include P in
theorem compiledGrammarNonemptyReady3435(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      (∃name,Name3331 (GlobalRawCode M F m) name)→
      let n:=A.mul m (num M 3)
      let B:=paidRow A (A.succ m) (tokenBudget A m)
      let T:=setupTime A B n
      ∃cap W row,MaxName3331 (GlobalRawCode M F m) cap∧
      WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
      leP A row T∧leP A (A.succ cap) m∧
      GrammarQueryReady3435 A P (wrapQ A P q) b' n T row (A.succ cap) F W:=by
  obtain ⟨b',e',hgen⟩:=compiledGrammarReady3435 A P q b e R hs
  refine ⟨b',e',fun m F hhead hg hn=>?_⟩
  obtain ⟨W,row,mx,hctx,hrow,hm,hready,hwidth⟩:=hgen m F hhead hg
  rcases hwidth with ⟨_,hn'⟩|⟨cap,hcap,he⟩
  · exact False.elim (hn' hn)
  · subst mx
    exact ⟨cap,W,row,hcap,hctx,hrow,hm,hready⟩

-- Actual original raw verifier supplies the same required assignment
-- payload width (with one extra marker), not a solver correctness premise.
include P in
theorem compiledVerifierReady3435(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F a,GlobalRawVerifier M F a m→
      let n:=A.mul m (num M 3)
      let B:=paidRow A (A.succ m) (tokenBudget A m)
      let T:=setupTime A B n
      ∃cap W row,MaxName3331 (GlobalRawCode M F m) cap∧
      (M).length a=sc M (A.succ cap)∧(M).bit (A.succ cap) a∧
      WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
      leP A row T∧leP A (A.succ cap) m∧
      GrammarQueryReady3435 A P (wrapQ A P q) b' n T row (A.succ cap) F W:=by
  obtain ⟨b',e',hgen⟩:=compiledGrammarNonemptyReady3435 A P q b e R hs
  refine ⟨b',e',fun m F a hv=>?_⟩
  obtain ⟨hhead,hgrammar,cap,hlen,hmark,hcap,hHit⟩:=(@verifier_split3331 M F a m).mp hv
  obtain ⟨cap',W,row,hcap',hctx,hrow,hm,hready⟩:=hgen m F hhead hgrammar ⟨cap,hcap.2⟩
  have he:cap'=cap:=le_antisymm A C _ _ (hcap.1 cap' hcap'.2) (hcap'.1 cap hcap.2)
  subst cap'
  change (M).length a=sc M (sc M cap) at hlen
  change (M).bit (sc M cap) a at hmark
  rw [scEq3005 A P cap] at hlen hmark
  exact ⟨cap,W,row,hcap,hlen,hmark,hctx,hrow,hm,hready⟩

#print axioms compiledGrammarReady3435
#print axioms compiledGrammarNonemptyReady3435
#print axioms compiledVerifierReady3435
end ATG.PAResearch.Z3435
