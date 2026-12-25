import PaperIMFVNativeFinish
import PaperIOrdinaryInterpreterTransfer

/-! Literal two-sided MFV terminal independence descends from the
full separately fixed prime subpower theory to its exact proper
rational interpreter union and every proper rational stage. This is
not a statement about arbitrary intermediate theories or PV1/TV0. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.GuardedSubpowerDiagonal
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open PaperI.AdviceTheory PaperI.OrdinaryInterpreterTransfer
open PaperI.MFV.NativeSolver
noncomputable section

def MFVIndependent (T : Theory) : Prop :=
  (¬Provable T MFVTDec∧¬Provable T (.not MFVTDec))∧
  (¬Provable T MFVUDec∧¬Provable T (.not MFVUDec))

theorem standard_actual_mfv_both (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s MFVTDec∧Holds stdCanonical n s MFVUDec :=
  standard_MFV_both_of_native native_clock_mfv n s

theorem actual_mfv_full_prime_independent (p : Nat) [Fact p.Prime] :
    MFVIndependent (theory p subpowerGuards) :=
  actual_mfv_independent p

theorem mfv_independent_subtheory (p : Nat) [Fact p.Prime] (T : Theory)
    (hT:∀ φ,T φ→Provable (theory p subpowerGuards) φ) :
    MFVIndependent T := by
  have h:=actual_mfv_independent p
  exact ⟨⟨fun d=>h.1.1 (derives_replace hT d),fun d=>h.1.2 (derives_replace hT d)⟩,
    ⟨fun d=>h.2.1 (derives_replace hT d),fun d=>h.2.2 (derives_replace hT d)⟩⟩

theorem mfv_independent_axiom_subset (p : Nat) [Fact p.Prime] (T : Theory)
    (hT:∀ φ,T φ→theory p subpowerGuards φ) :
    MFVIndependent T :=
  mfv_independent_subtheory p T (fun φ h=>.axiomOf (hT φ h))

theorem mfv_anchored_union_independent (p : Nat) [Fact p.Prime] :
    MFVIndependent (anchoredProperUnion p) :=
  mfv_independent_subtheory p _ (anchoredProperUnion_axiom_subpower p)

theorem mfv_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    MFVIndependent (anchoredStage p a d) := by
  have h:=mfv_anchored_union_independent p
  exact ⟨⟨fun r=>h.1.1 (derives_mono (anchoredStage_in_union p a d ha had) r),
    fun r=>h.1.2 (derives_mono (anchoredStage_in_union p a d ha had) r)⟩,
    ⟨fun r=>h.2.1 (derives_mono (anchoredStage_in_union p a d ha had) r),
    fun r=>h.2.2 (derives_mono (anchoredStage_in_union p a d ha had) r)⟩⟩

theorem mfv_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    MFVIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h:=mfv_anchored_stage_independent 2 a d ha had
  have hm : ∀ z,interpreterStage a d z→anchoredStage 2 a d z := by
    intro z hz
    rcases hz with hv|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact ⟨⟨fun r=>h.1.1 (derives_mono hm r),fun r=>h.1.2 (derives_mono hm r)⟩,
    ⟨fun r=>h.2.1 (derives_mono hm r),fun r=>h.2.2 (derives_mono hm r)⟩⟩

theorem mfv_V0_independent : MFVIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact mfv_independent_axiom_subset 2 _ (fun z hz=>Or.inl hz)

#print axioms standard_actual_mfv_both
#print axioms actual_mfv_full_prime_independent
#print axioms mfv_independent_subtheory
#print axioms mfv_independent_axiom_subset
#print axioms mfv_anchored_union_independent
#print axioms mfv_anchored_stage_independent
#print axioms mfv_bare_stage_independent
#print axioms mfv_V0_independent
end
end PaperI.MFV
