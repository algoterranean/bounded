import GuardedFiniteAxiomatizable

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Exact c.e. axiomatizability of the actual finite mixed antichain
from the two STANDARD general logic interfaces alone. Sufficiency
uses the concrete effective prime-only axioms and actual model
equivalence, not a uniform variable-modulus code assumption. -/
theorem finite_antichain_axiomatizable_iff_of_logic (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hEnum : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T))
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  apply finite_antichain_axiomatizable_iff p q hpq u hu hs ht hEnum
  intro v hv h₁ h₂
  have he:=hEnum _ (primeOnly_godelEnumerable p q closedV0_godelEnumerable h₁ h₂)
  rw [←hComplete,primeOnly_semantic_equiv p q v.1 v.2,hComplete] at he
  exact he

#print axioms finite_antichain_axiomatizable_iff_of_logic
end
end ATG.GuardedResourcePrograms
