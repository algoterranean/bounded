import PaperIIOrdinaryTV0Independence1070
/-! Scope of formulation robustness: internal provable equivalence, not
merely equivalence in the standard natural numbers. Both syntactic
nonproof directions transfer in the exact old-language proof calculus. -/
namespace ATG.PaperII.OrdinaryFormulationTransfer1070
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.OrdinaryVerifier PNP.Complexity
open OrdinaryTV0Independence1070
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker

theorem neg_transfer {T:Theory}{p q:FullFormula}(hpq:Provable T (.implies p q))
    (hnq:Provable T (.not q)):Provable T (.not p):=by
  apply Derives.notI
  refine Derives.notE (Derives.weakening (fun a ha=>False.elim (List.not_mem_nil ha)) hnq) ?_
  refine Derives.impE (Derives.weakening (fun a ha=>False.elim (List.not_mem_nil ha)) hpq) ?_
  exact Derives.hyp (by simp)

theorem independence_transfer {T:Theory}{p q:FullFormula}
    (hpq:Provable T (.implies p q))(hqp:Provable T (.implies q p))
    (h:¬Provable T p∧¬Provable T (.not p)):¬Provable T q∧¬Provable T (.not q):=
  ⟨fun hq=>h.1 (Derives.impE hqp hq),fun hnq=>h.2 (neg_transfer hpq hnq)⟩

/-- Every formula genuinely proved equivalent to the ordinary terminal
sentence inside this exact TV0 calculus has the same conditional
independence, with no assumption that standard-equivalence implies
provable-equivalence. -/
theorem ordinary_tv0_equivalent_independent (pcm:PCM V FP PS H PC)(hne:PneqNP)(q:FullFormula)
    (hpq:Provable TV0Axiom (.implies OrdinaryTDecFormula q))
    (hqp:Provable TV0Axiom (.implies q OrdinaryTDecFormula)):
    ¬Provable TV0Axiom q∧¬Provable TV0Axiom (.not q):=
  independence_transfer hpq hqp (ordinary_tv0_independent_from_PneqNP_PCM pcm hne)

#print axioms neg_transfer
#print axioms independence_transfer
#print axioms ordinary_tv0_equivalent_independent
end ATG.PaperII.OrdinaryFormulationTransfer1070
