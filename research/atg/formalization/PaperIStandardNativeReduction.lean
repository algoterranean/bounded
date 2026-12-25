import PaperIRawSearchDecisionCompiler
import PaperIHardStandardSearchCheck
import PaperIHardStandardTruth
import PaperIStandardClocked
import PaperIHardStandardConditional

/-! Close the actual original standard-side logical gap using the
concrete native search-to-total-decision compiler. No abstract
complexity-class closure or first-terminal existence is assumed. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATG.PaperII PaperI.Native
open PCMKernelClosure PCMClocked PCMEnum
open PaperI.RawSearchDecisionCompiler PaperI.StandardClocked
open PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem native_polySAT_equiv_clockSAT : NativePolySAT↔NativeClockSAT := by
  constructor
  · rintro ⟨E,C,d,hd,hE,h⟩
    have hcanon:Canon E:=by
      obtain ⟨body,hbody,_,_,_,_⟩:=parseMarked_exact hE
      rw [hbody];exact PaperI.AdviceGrant.marked_canon _
    let E':stdCanonical.Str:=⟨E,hcanon⟩
    refine ⟨E',C,d,hE,hd,?_⟩
    intro F
    obtain ⟨t,cs,v,ht,hf,hstate,hcorrect⟩:=h F
    exact ⟨v,t,cs,hf,hstate,ht,hcorrect⟩
  · rintro ⟨E,C,d,hE,hd,h⟩
    refine ⟨E.val,C,d,hd,hE,?_⟩
    intro F
    obtain ⟨v,t,cs,hf,hstate,ht,hcorrect⟩:=h F
    exact ⟨t,cs,v,ht,hf,hstate,hcorrect⟩

theorem nativeFixedSolver_polySAT (d : Nat) (hd:0<d) (h : NativeFixedSolver d) :
    NativeClockSAT := by
  obtain ⟨r,hr⟩:=fixed_solver_implies_search_check d hd h
  exact native_polySAT_equiv_clockSAT.mp (native_search_to_poly_decision r hr)

theorem standard_original_search_to_decision (d : Nat) (hd:0<d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula := by
  intro h
  exact (standard_ordinary_TDec_native n s).mpr (nativeFixedSolver_polySAT d hd (original_lower_false_has_solver d n s h))

theorem original_bridge_independent (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (bridgeStatement d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (bridgeStatement d)) :=
  original_bridge_of_standard_reduction d hd n s (standard_original_search_to_decision d (by omega) n s)

theorem original_bare_union_bridge_independent (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable bareProperUnion (bridgeStatement d) ∧
    ¬Provable bareProperUnion (.not (bridgeStatement d)) :=
  original_bare_union_bridge_independent_of_reduction d hd n s (standard_original_search_to_decision d (by omega) n s)

theorem original_bare_stage_bridge_independent (d a b : Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (bridgeStatement d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (bridgeStatement d)) :=
  original_bare_stage_bridge_independent_of_reduction d a b hd ha hab n s (standard_original_search_to_decision d (by omega) n s)

theorem original_lower_independent_if_no_native_polySAT (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) := by
  have hs:Holds stdCanonical n s (OriginalLower d) := by
    by_contra h
    exact hNP ((standard_ordinary_TDec_native n s).mp (standard_original_search_to_decision d (by omega) n s h))
  exact original_lower_independent_if_standard d hd n s hs

theorem original_bare_union_lower_independent_if_no_native_polySAT (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) := by
  have h:=original_lower_independent_if_no_native_polySAT d hd n s hNP
  have hsub : ∀ z,bareProperUnion z→Provable (theory 1 subpowerGuards) z :=
    fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)
  exact ⟨fun p=>h.1 (derives_replace hsub p),fun p=>h.2 (derives_replace hsub p)⟩

theorem original_bare_stage_lower_independent_if_no_native_polySAT (d a b : Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) (hNP:¬NativeClockSAT) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d)) := by
  have h:=original_bare_union_lower_independent_if_no_native_polySAT d hd n s hNP
  exact ⟨fun p=>h.1 (derives_mono (bare_stage_subset a b ha hab) p),
    fun p=>h.2 (derives_mono (bare_stage_subset a b ha hab) p)⟩

theorem standard_theta_exact (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s Theta↔¬NativeClockSAT := by
  change (¬Holds stdCanonical n s OrdinaryTDecFormula)↔_
  rw [standard_ordinary_TDec_native]

#print axioms native_polySAT_equiv_clockSAT
#print axioms nativeFixedSolver_polySAT
#print axioms standard_original_search_to_decision
#print axioms original_bridge_independent
#print axioms original_bare_union_bridge_independent
#print axioms original_bare_stage_bridge_independent
#print axioms original_lower_independent_if_no_native_polySAT
#print axioms original_bare_union_lower_independent_if_no_native_polySAT
#print axioms original_bare_stage_lower_independent_if_no_native_polySAT
#print axioms standard_theta_exact
end
end PaperI.HardNative
