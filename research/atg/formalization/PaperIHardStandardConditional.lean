import PaperIHardOriginalTheory

/-! The final logical consequences of the standard native
search-to-decision reduction, explicitly separated from the already
verified unconditional model-side refutations. No commitment about
the truth of P=NP is made. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.GuardedSubpowerDiagonal PaperI.AdviceTheory PaperI.OrdinaryVerifier
open PaperI.OrdinaryInterpreterTransfer
noncomputable section

theorem standard_bridge_of_reduction (d : Nat) (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hReduction:¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula) :
    Holds stdCanonical n s (bridgeStatement d) := by
  intro h
  by_contra hn
  exact h (hReduction hn)

theorem original_bare_union_bridge_independent_of_reduction (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hReduction:¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula) :
    ¬Provable bareProperUnion (bridgeStatement d) ∧
    ¬Provable bareProperUnion (.not (bridgeStatement d)) := by
  have h:=original_bridge_of_standard_reduction d hd n s hReduction
  have hsub : ∀ z,bareProperUnion z→Provable (theory 1 subpowerGuards) z :=
    fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)
  exact ⟨fun p=>h.1 (derives_replace hsub p),fun p=>h.2 (derives_replace hsub p)⟩

theorem original_bare_union_both_independent_of_theta (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hTheta:Holds stdCanonical n s Theta)
    (hReduction:¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula) :
    (¬Provable bareProperUnion (OriginalLower d) ∧ ¬Provable bareProperUnion (.not (OriginalLower d))) ∧
    (¬Provable bareProperUnion (bridgeStatement d) ∧ ¬Provable bareProperUnion (.not (bridgeStatement d))) := by
  have hB:=standard_bridge_of_reduction d n s hReduction
  exact original_bare_union_independent_if_standard d hd n s (hB hTheta) hB

theorem original_bare_stage_bridge_independent_of_reduction (d a b : Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hReduction:¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (bridgeStatement d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (bridgeStatement d)) := by
  have h:=original_bare_union_bridge_independent_of_reduction d hd n s hReduction
  exact ⟨fun p=>h.1 (derives_mono (bare_stage_subset a b ha hab) p),fun p=>h.2 (derives_mono (bare_stage_subset a b ha hab) p)⟩

#print axioms standard_bridge_of_reduction
#print axioms original_bare_union_bridge_independent_of_reduction
#print axioms original_bare_union_both_independent_of_theta
#print axioms original_bare_stage_bridge_independent_of_reduction
end
end PaperI.HardNative
