import QuerySlice3443
namespace ATG.PAResearch.Z3443
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.D3356 ATG.PAResearch.D3428 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
noncomputable def grammarSetupBound3443(m:A.α):A.α:=
  setupTime A (paidRow A (A.succ m) (tokenBudget A m)) (A.mul m (num M 3))

-- Any larger paid horizon, chosen before construction of the history.
-- No truncation, recomputation from a different code or horizon change
-- occurs at the end of grammar setup.
include P in
theorem compiledGrammarHorizon3443(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F T,@RawHead3331 M F m→GlobalRawGrammar M (GlobalRawCode M F m) m→
      leP A (grammarSetupBound3443 A P m) T→
      let n:=A.mul m (num M 3)
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F∧
      leP A row (grammarSetupBound3443 A P m)∧leP A mx m∧
      GrammarQueryReady3435 A P (wrapQ A P q) b' n T row mx F W∧
      QueryReadback3443 A P (wrapQ A P q) b' n T row mx W F∧
      ((mx=A.zero∧¬(∃name,Name3331 (GlobalRawCode M F m) name))∨
        ∃cap,MaxName3331 (GlobalRawCode M F m) cap∧mx=A.succ cap):=by
  obtain ⟨b',e',hgen⟩:=compiledWidthCtx A P q b e R hs
  refine ⟨b',e',fun m F T hhead hg hbound=>?_⟩
  let n:=A.mul m (num M 3)
  let B:=paidRow A (A.succ m) (tokenBudget A m)
  obtain ⟨hlen,hbit⟩:=rawHeadWidth3427 A P F m hhead
  obtain ⟨W,hctx⟩:=hgen n T F hlen hbit
  have hback:leP A B (backTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hcopy:leP A (backTime A B n) (copyTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hlast:leP A (copyTime A B n) (setupTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hT:leP A B T:=le_trans A C _ _ _ hback (le_trans A C _ _ _ hcopy (le_trans A C _ _ _ hlast hbound))
  obtain ⟨row,mx,hpay,hmx,hMax,hf⟩:=semanticFullWidth A P (wrapParams A P q b e R) m (wrapQ A P q) b' n T e' W F hctx rfl rfl hT
  have hp:leP A (setupTime A row n) (grammarSetupBound3443 A P m):=setupMono A P row B n hpay
  have hf':=actualSetupQuery A P _ _ _ _ _ _ _ _ _ _ hctx (le_trans A C _ _ _ hp hbound) hf
  have htapePay:=le_trans A C _ _ _ (queryTapePay3435 A P m mx n hmx) hbound
  have htape:=actualGrammarTape3435 A P _ _ _ _ _ _ _ _ hf' htapePay
  have hread:=actualState13Read3435 A P _ _ _ _ _ _ _ _ hf' htape
  obtain ⟨V,hV⟩:=actualQueryReadback3443 A P (wrapQ A P q) b' n T (setupTime A row n) mx W
  rw [scEq3005 A P] at hlen
  have he:=queryReadbackEqual3443 A P _ _ _ _ _ _ _ _ _ hlen htape hV
  subst V
  refine ⟨W,setupTime A row n,mx,hctx,hp,hmx,⟨hf',htape,hread⟩,hV,?_⟩
  rcases zero_or_succ A C mx with he|⟨z,he⟩
  · exact Or.inl ⟨he,(zeroMaxIffNoName3427 A P F m mx hg hMax).mp he⟩
  · exact Or.inr (positiveMaxName3427 A P F m mx hg hMax (he.symm ▸ succ_pos A C _))

#print axioms compiledGrammarHorizon3443
end ATG.PAResearch.Z3443
