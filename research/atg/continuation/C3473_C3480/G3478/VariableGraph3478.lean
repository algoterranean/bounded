import FixedWitness3478

set_option maxHeartbeats 3000000
namespace G3478
open G3470 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier

-- Any bounded single-string existential in the actual old language,
-- with arbitrary variable witness length <=B. Every admissible graph
-- witness is the same genuine marked historical CNF.
theorem variable_bound_graph_cook (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(k m:Nat)(hk:2≤k)(hp:formulaScoped m k (fixedWitnessMatrix p))
    (n:NEnv M)(s s':SEnv M)(B S:M.Num)
    (hN:∀i,i<m→M.length (s' (k+i))=push B n i)
    (hS:Agree k s' s)
    (h2:M.le (nv M 2) S)(hW:M.le (suc M B) S)(hB:M.le B S)
    (h0:M.le M.zero S)(hs:∀i,M.le (M.length (s' i)) S) :
    (∃ Z V:M.Str,rawCookGraph M s' (remap k (fixedWitnessMatrix p)) S B M.zero M.zero M.zero Z V) ∧
    (∀ Z V:M.Str,rawCookGraph M s' (remap k (fixedWitnessMatrix p)) S B M.zero M.zero M.zero Z V→
      MarkedI M V ∧ (OrdinarySatI M V↔
        ∃ Y:M.Str,M.le (M.length Y) B∧Eval M n (replaceTrace M s Y) p)) := by
  obtain ⟨he,hc⟩:=all_param_graph_cook M H (fixedWitnessMatrix p) k m hk hp
    (push B n) s s' hN hS S B h2 hW hB h0 hs
  refine ⟨he,?_⟩
  intro Z V h
  have hh:=hc Z V h
  exact ⟨hh.1,hh.2.trans (fixed_witness_equiv M H p n s B)⟩

#print axioms variable_bound_graph_cook
end G3478
