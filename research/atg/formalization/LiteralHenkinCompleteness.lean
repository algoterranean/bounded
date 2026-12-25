import LiteralHenkinTruth
import GuardedEffectivityCardinality
import TV0MixedSemanticOrder

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

/-- Actual countermodel to any nonderivable closed sentence over a closed
    axiom theory, constructed from the literal calculus's consistent
    context, not assumed from a completeness metatheorem. -/
theorem literal_countermodel (T : Theory) (hc : ∀ z,T z→fullScoped 0 0 z)
    (p : FullFormula) (hp : fullScoped 0 0 p) (hn : ¬Provable T p) :
    ∃ M : Model.{0,0}, Satisfies M T ∧ ∃ n s,¬Holds M n s p := by
  let S : HenkinState T := ⟨hc,[p.not],fun h=>hn (.classicalE h)⟩
  let ne:=S.numEnv NTerm.var
  let se:=S.strEnv id
  refine ⟨S.model,?_,ne,se,?_⟩
  · intro q hq n s
    apply (full_local S.model q (hc q hq)
      (n:=ne) (n':=n) (s:=se) (s':=s) (by simp [Agree]) (by simp [Agree])).mp
    apply (S.full_truth q _ _).mpr
    rw [subst_id]
    exact S.from0 (.axiomOf hq)
  · intro h
    have hH := (S.full_truth p _ _).mp h
    rw [subst_id] at hH
    exact (S.not_iff p).mp (henkin_initial T [p.not] _ (by simp)) hH

/-- Literal syntactic completeness for closed theories and closed formulas.
    No extra logical axiom is used. Both sorts of the constructed model
    are nonempty term quotients. -/
theorem literal_closed_complete (T : Theory) (hc : ∀ z,T z→fullScoped 0 0 z)
    (p : FullFormula) (hp : fullScoped 0 0 p) :
    Provable T p ↔ ∀ M : Model.{0,0},Satisfies M T→∀ n s,Holds M n s p := by
  classical
  constructor
  · intro hd M hM n s
    exact theorem_sound hd M hM n s
  · intro h
    by_contra hn
    obtain ⟨M,hM,n,s,hn⟩:=literal_countermodel T hc p hp hn
    exact hn (h M hM n s)

theorem literal_semanticClosed_eq_syntacticClosed (T : Theory)
    (hc : ∀ z,T z→fullScoped 0 0 z) :
    semanticClosed T=syntacticClosed T := by
  funext p
  apply propext
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,(literal_closed_complete T hc p hp).mpr h⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,(literal_closed_complete T hc p hp).mp h⟩

end ATG.TwoSorted
#print axioms ATG.TwoSorted.literal_countermodel
#print axioms ATG.TwoSorted.literal_closed_complete
#print axioms ATG.TwoSorted.literal_semanticClosed_eq_syntacticClosed
