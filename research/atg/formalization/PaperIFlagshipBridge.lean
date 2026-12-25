import PaperIStandardNativeReduction

/-! Exact manuscript Theorem 1.2 consequences after the genuine
standard native search-to-decision compiler. Deductive subtheory
transfer for the literal original normalized statements. The
conventional external complexity interpretation of NativeClockSAT
is separate from the mechanized native theorem. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.GuardedSubpowerDiagonal PaperI.AdviceTheory PaperI.OrdinaryVerifier
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

noncomputable section

/-- Actual internal implication independence in EVERY deductive
subtheory of the stated full pure subpower theory. Both polarities
are unconditional, irrespective of standard SAT hardness. -/
theorem flagship_bridge_independent_subtheory (d:Nat) (hd:2≤d)
    (T:Theory) (hsub:∀ z,T z→Provable (theory 1 subpowerGuards) z)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable T (bridgeStatement d) ∧ ¬Provable T (.not (bridgeStatement d)) := by
  have h:=original_bridge_independent d hd n s
  exact ⟨fun p=>h.1 (derives_replace hsub p),fun p=>h.2 (derives_replace hsub p)⟩

/-- Under absence of actual total polynomial native SAT decision, the
original fixed-degree lower sentence also has BOTH nonproofs throughout
the same deductive subtheories. The hypothesis is the explicit native
standard statement, not a hidden axiom of the bounded theory. -/
theorem flagship_lower_independent_subtheory (d:Nat) (hd:2≤d)
    (T:Theory) (hsub:∀ z,T z→Provable (theory 1 subpowerGuards) z)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable T (OriginalLower d) ∧ ¬Provable T (.not (OriginalLower d)) := by
  have h:=original_lower_independent_if_no_native_polySAT d hd n s hNP
  exact ⟨fun p=>h.1 (derives_replace hsub p),fun p=>h.2 (derives_replace hsub p)⟩

theorem flagship_lower_independent_bare_union (d:Nat) (hd:2≤d)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) :=
  flagship_lower_independent_subtheory d hd bareProperUnion
    (fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)) n s hNP

theorem flagship_lower_independent_bare_stage (d a b:Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d)) := by
  have h:=flagship_lower_independent_bare_union d hd n s hNP
  exact ⟨fun p=>h.1 (derives_mono (bare_stage_subset a b ha hab) p),
    fun p=>h.2 (derives_mono (bare_stage_subset a b ha hab) p)⟩

#print axioms flagship_bridge_independent_subtheory
#print axioms flagship_lower_independent_subtheory
#print axioms flagship_lower_independent_bare_union
#print axioms flagship_lower_independent_bare_stage
end
end PaperI.HardNative
