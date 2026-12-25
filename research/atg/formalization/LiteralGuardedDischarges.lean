import LiteralContextProofEnumeration
import GuardedSemanticCompactFamilies
import GuardedEffectiveDischarge
import GuardedCompactExactEffectivity

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- General effective consequence enumeration for the actual semantic
    closed theory has now no completeness interface. -/
theorem alternatePareto_effective_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (x : ParetoParameter) :
    (∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticMixedPareto p q x) ↔
      ComputableParetoReal x.val :=
  alternatePareto_effective_iff p q hpq x actual_semantic_enum

theorem semanticCommon_eq_compactCommon (p q : Nat) (A : Set ResourcePoint) :
    semanticCommon p q A=compactCommon p q A := by
  funext z
  apply propext
  unfold semanticCommon compactCommon
  simp only [literal_semanticClosed_eq_syntacticClosed_all,syntacticClosed,
    closedTwoPrimeConsequences,mixedPointTheory]

/-- The compact common semantic theorem set and actual explicitly
    enumerable finite derivation theorem set are literally identical. -/
theorem compact_semantic_enumerable_iff_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty) (hP:∀ u∈A,properPoint u) :
    GodelEnumerable (semanticCommon p q A)↔CEBoxAvoid A := by
  rw [semanticCommon_eq_compactCommon]
  exact compact_common_enumerable_iff_boxes p q hpq A hA hn hP

theorem compact_semantic_axiomatizable_iff_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty) (hP:∀ u∈A,properPoint u) :
    (∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticCommon p q A)↔CEBoxAvoid A := by
  simp only [literal_semanticClosed_eq_syntacticClosed_all,semanticCommon_eq_compactCommon]
  exact compact_common_axiomatizable_iff_boxes p q hpq A hA hn hP

theorem compact_semantic_enumerable_iff_rect (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty)
    (hU:relativeUpper R.region A) :
    GodelEnumerable (semanticCommon p q A)↔CEOpenRectCover R.region A := by
  rw [semanticCommon_eq_compactCommon]
  exact compact_common_enumerable_iff_rect p q hpq R A hA hn hU

theorem finite_semantic_axiomatizable_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2)) :
    (∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  simp only [literal_semanticClosed_eq_syntacticClosed_all,semanticCommon_eq_compactCommon]
  exact finite_antichain_axiomatizable_iff_of_logic p q hpq u hu hs ht actual_syntactic_enum
    literal_semanticClosed_eq_syntacticClosed_all

end
end ATG.GuardedResourcePrograms
#print axioms ATG.GuardedResourcePrograms.alternatePareto_effective_exact
#print axioms ATG.GuardedResourcePrograms.semanticCommon_eq_compactCommon
#print axioms ATG.GuardedResourcePrograms.compact_semantic_enumerable_iff_boxes
#print axioms ATG.GuardedResourcePrograms.compact_semantic_axiomatizable_iff_boxes
#print axioms ATG.GuardedResourcePrograms.compact_semantic_enumerable_iff_rect
#print axioms ATG.GuardedResourcePrograms.finite_semantic_axiomatizable_iff
