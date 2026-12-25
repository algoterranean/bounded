import PaperIHardTheory
import PaperIOrdinaryInterpreterTransfer

/-! The same actual hard PMM generator, reserved appointments, named
hull and verified lower/terminal failure jointly satisfy all literal
separately fixed subpower grants. Neither cofinality nor growth is
assumed after extracting a seed. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedSubpowerDiagonal
open PaperI.AdviceTheory PaperI.AdviceGrant PaperI.OrdinaryVerifier
open PaperI.OrdinaryUDecStandard PaperI.OrdinaryInterpreterTransfer
open PaperI.PMM
noncomputable section
set_option maxHeartbeats 1800000

theorem hard_anchored_union_joint_nonproof :
    ¬Provable (anchoredProperUnion 1) OrdinaryUDecFormula ∧
    ¬Provable (anchoredProperUnion 1) OrdinaryTDecFormula ∧
    ∀ d≥2,¬Provable (anchoredProperUnion 1) (LowerExpanded d) := by
  have h:=hard_subpower_joint_nonproof
  exact ⟨fun p=>h.1 (derives_replace (anchoredProperUnion_axiom_subpower 1) p),
    fun p=>h.2.1 (derives_replace (anchoredProperUnion_axiom_subpower 1) p),
    fun d hd p=>h.2.2 d hd (derives_replace (anchoredProperUnion_axiom_subpower 1) p)⟩

theorem hard_anchored_union_ordinary_UDec_independent :
    ¬Provable (anchoredProperUnion 1) OrdinaryUDecFormula ∧
    ¬Provable (anchoredProperUnion 1) (.not OrdinaryUDecFormula) := by
  have h:=hard_subpower_ordinary_UDec_independent
  exact ⟨fun p=>h.1 (derives_replace (anchoredProperUnion_axiom_subpower 1) p),
    fun p=>h.2 (derives_replace (anchoredProperUnion_axiom_subpower 1) p)⟩

/-- Bare Rev941 hierarchy, with V0 and every positive proper rational
interpreter axiom. No anchored modular or true-universal axiom is
required to state this smaller theory. -/
def bareProperUnion (z : FullFormula) : Prop :=
  V0.Axiom z ∨ ∃ a d,0<a ∧ a<d ∧ z=ATGPaperIIIInterpreterGrant.BGrant a d

theorem bareProperUnion_subset (z : FullFormula) (hz:bareProperUnion z) : anchoredProperUnion 1 z := by
  rcases hz with hv|⟨a,d,ha,hd,rfl⟩
  · exact Or.inl (Or.inl hv)
  · exact Or.inr ⟨a,d,ha,hd,rfl⟩

theorem bare_stage_subset (a d : Nat) (ha:0<a) (hd:a<d) (z : FullFormula)
    (hz:ATGPaperIIIInterpreterSchedule.interpreterStage a d z) : bareProperUnion z := by
  rcases hz with hv|rfl
  · exact Or.inl hv
  · exact Or.inr ⟨a,d,ha,hd,rfl⟩

theorem hard_proper_union_model :
    ∃ G : AdviceSeed,G.m=1 ∧ Satisfies (hull G) (anchoredProperUnion 1) ∧
      Satisfies (hull G) bareProperUnion ∧
      (∀ a d,0<a→a<d→Satisfies (hull G) (ATGPaperIIIInterpreterSchedule.interpreterStage a d)) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  obtain ⟨G,hm,hT,hU,hL⟩:=actual_hard_subpower_model
  have hA : Satisfies (hull G) (anchoredProperUnion 1) := by
    intro z hz n s
    exact theorem_sound (anchoredProperUnion_axiom_subpower 1 z hz) _ hT n s
  have hB : Satisfies (hull G) bareProperUnion:=fun z hz=>hA z (bareProperUnion_subset z hz)
  exact ⟨G,hm,hA,hB,fun a d ha hd z hz=>hB z (bare_stage_subset a d ha hd z hz),hU,hL⟩

theorem hard_bare_union_joint_nonproof :
    ¬Provable bareProperUnion OrdinaryUDecFormula ∧
    ¬Provable bareProperUnion OrdinaryTDecFormula ∧
    ∀ d≥2,¬Provable bareProperUnion (LowerExpanded d) := by
  have h:=hard_anchored_union_joint_nonproof
  exact ⟨fun p=>h.1 (derives_mono bareProperUnion_subset p),
    fun p=>h.2.1 (derives_mono bareProperUnion_subset p),
    fun d hd p=>h.2.2 d hd (derives_mono bareProperUnion_subset p)⟩

theorem hard_bare_union_ordinary_UDec_independent :
    ¬Provable bareProperUnion OrdinaryUDecFormula ∧
    ¬Provable bareProperUnion (.not OrdinaryUDecFormula) := by
  have h:=hard_anchored_union_ordinary_UDec_independent
  exact ⟨fun p=>h.1 (derives_mono bareProperUnion_subset p),
    fun p=>h.2 (derives_mono bareProperUnion_subset p)⟩

#print axioms hard_anchored_union_joint_nonproof
#print axioms hard_anchored_union_ordinary_UDec_independent
#print axioms bareProperUnion_subset
#print axioms bare_stage_subset
#print axioms hard_proper_union_model
#print axioms hard_bare_union_joint_nonproof
#print axioms hard_bare_union_ordinary_UDec_independent
end
end PaperI.HardNative
