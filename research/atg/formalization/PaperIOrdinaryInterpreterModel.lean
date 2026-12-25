import PaperIOrdinaryInterpreterTransfer

namespace PaperI.OrdinaryInterpreterTransfer
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open PaperI.OrdinaryVerifier PaperI.AdviceTheory ATG.GuardedSubpowerDiagonal
open ATGPaperIIIInterpreterSchedule

/-- The *same* actual nonstandard advice hull, rather than a separate
    consistency model for each rational scale, satisfies every proper B
    grant, the full fixed-characteristic anchor, and the selected true
    universal bounded facts; both ordinary totality formulas fail there. -/
theorem ordinary_anchored_union_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ∃ G : AdviceSeed,G.m=p ∧ Satisfies (hull G) (anchoredProperUnion p) ∧
      (∀ n s,¬Holds (hull G) n s OrdinaryUDecFormula) ∧
      (∀ n s,¬Holds (hull G) n s OrdinaryTDecFormula) := by
  obtain ⟨G,hp,hG,hU,hT⟩:=ordinary_actual_full_subpower_countermodel p q hpq
  refine ⟨G,hp,?_,hU,hT⟩
  intro z hz n s
  exact theorem_sound (anchoredProperUnion_axiom_subpower p z hz) (hull G) hG n s

theorem ordinary_anchored_union_countermodel_all_stages (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ∃ G : AdviceSeed,G.m=p ∧
      (∀ a d,0<a→a<d→Satisfies (hull G) (anchoredStage p a d)) ∧
      (∀ n s,¬Holds (hull G) n s OrdinaryUDecFormula) := by
  obtain ⟨G,hp,hH,hU,_⟩:=ordinary_anchored_union_countermodel p q hpq
  exact ⟨G,hp,fun a d ha had z hz=>hH z (anchoredStage_in_union p a d ha had z hz),hU⟩

end PaperI.OrdinaryInterpreterTransfer
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_anchored_union_countermodel
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_anchored_union_countermodel_all_stages
