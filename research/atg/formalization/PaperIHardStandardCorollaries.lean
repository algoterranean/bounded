import PaperIHardStandardExact
import PaperIHardOriginalTheory
import PaperIStandardClocked

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.AdviceTheory PaperI.OrdinaryVerifier PaperI.StandardClocked
open PaperI.OrdinaryInterpreterTransfer
open ATG.GuardedSubpowerDiagonal
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual deterministic run and verifier, not a SAT oracle or an
unfounded decision-machine simulation. This Boolean computation uses
the exact native fixed clock and actual observed append output. -/
def nativeFixedRows (d : Nat) (C : Code) (f : Bits) : List Config :=
  let T:=(f.length+2)^d
  makeChain (step .search (some C) f) (initial .search (some C) T) T

def nativeFixedVerdict (d : Nat) (C : Code) (f : Bits) : Bool :=
  let T:=(f.length+2)^d
  let c:=(nativeFixedRows d C f).getD T (initial .search (some C) T)
  decide (c.state=C.q) && verify (mark f) (mark c.output)

theorem nativeFixedRows_checked (d : Nat) (C : Code) (f : Bits) :
    checkRows .search (some C) f ((f.length+2)^d) (nativeFixedRows d C f)=true := by
  apply (checkRows_exact _ _ _ _ _).mpr
  exact ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem nativeFixedVerdict_correct (d : Nat) (C : Code) (h:FixedSuccessAt d C) (f : Bits) :
    nativeFixedVerdict d C f=true ↔ ∃ w : Bits,verify (mark f) (mark w)=true := by
  unfold nativeFixedVerdict
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨_,h.2⟩
  · rintro ⟨w,hw⟩
    exact h f w (nativeFixedRows d C f) hw (nativeFixedRows_checked d C f)

theorem nativeFixedSolver_decides (d : Nat) (h:NativeFixedSolver d) :
    ∃ E : Bits,∃ C : Code,parseMarked .search E=some C∧
      ∀ f : Bits,nativeFixedVerdict d C f=true ↔∃ w : Bits,verify (mark f) (mark w)=true := by
  obtain ⟨E,C,hp,hC⟩:=h
  exact ⟨E,C,hp,nativeFixedVerdict_correct d C hC⟩

theorem original_lower_independent_native_failure (d : Nat) (hd:2≤d) (hf:NativeFixedFailure d) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) := by
  let ν : NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s : SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  exact original_lower_independent_if_standard d hd ν s (original_lower_standard_of_failure d hf ν s)

theorem original_lower_independent_all_subtheories (T : FullFormula→Prop)
    (hsub:∀ z,T z→Provable (theory 1 subpowerGuards) z)
    (d : Nat) (hd:2≤d) (hf:NativeFixedFailure d) :
    ¬Provable T (OriginalLower d) ∧ ¬Provable T (.not (OriginalLower d)) := by
  have h:=original_lower_independent_native_failure d hd hf
  exact ⟨fun p=>h.1 (derives_replace hsub p),fun p=>h.2 (derives_replace hsub p)⟩

theorem original_lower_independent_bare_union_native_failure (d : Nat) (hd:2≤d) (hf:NativeFixedFailure d) :
    ¬Provable bareProperUnion (OriginalLower d) ∧ ¬Provable bareProperUnion (.not (OriginalLower d)) :=
  original_lower_independent_all_subtheories bareProperUnion
    (fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)) d hd hf

theorem original_lower_independent_bare_stage_native_failure (d a b : Nat)
    (hd:2≤d) (ha:0<a) (hab:a<b) (hf:NativeFixedFailure d) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d)) := by
  have h:=original_lower_independent_bare_union_native_failure d hd hf
  exact ⟨fun p=>h.1 (derives_mono (bare_stage_subset a b ha hab) p),
    fun p=>h.2 (derives_mono (bare_stage_subset a b ha hab) p)⟩

/-- What remains for the manuscript's unconditional standard bridge is an
actual native decision implementation of the verified fixed-clock search
verdict. The equivalence below isolates exactly that compiler obligation. -/
theorem standard_bridge_exact_compiler (d : Nat) (ν : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical ν s (bridgeStatement d) ↔ (NativeFixedSolver d→NativeClockSAT) := by
  change ((¬Holds stdCanonical ν s OrdinaryTDecFormula)→Holds stdCanonical ν s (OriginalLower d))↔_
  rw [standard_ordinary_TDec_native,original_lower_standard_exact]
  -- De Morgan's contraposition at the genuine native semantic predicates.
  constructor
  · intro h hsol
    by_cases ht:NativeClockSAT
    · exact ht
    · exact ((nativeSolver_iff_not_failure d).mp hsol (h ht)).elim
  · intro h hNo
    by_cases hfail:NativeFixedFailure d
    · exact hfail
    · exact (hNo (h ((nativeSolver_iff_not_failure d).mpr hfail))).elim

theorem original_bridge_independent_of_native_compiler (d : Nat) (hd:2≤d)
    (hcompile:NativeFixedSolver d→NativeClockSAT) :
    ¬Provable (theory 1 subpowerGuards) (bridgeStatement d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (bridgeStatement d)) := by
  let ν : NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s : SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  exact original_bridge_independent_if_standard d hd ν s ((standard_bridge_exact_compiler d ν s).mpr hcompile)

#print axioms nativeFixedRows_checked
#print axioms nativeFixedVerdict_correct
#print axioms nativeFixedSolver_decides
#print axioms original_lower_independent_native_failure
#print axioms original_lower_independent_all_subtheories
#print axioms original_lower_independent_bare_union_native_failure
#print axioms original_lower_independent_bare_stage_native_failure
#print axioms standard_bridge_exact_compiler
#print axioms original_bridge_independent_of_native_compiler
end
end PaperI.HardNative
