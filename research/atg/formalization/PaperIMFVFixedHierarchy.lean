import PaperIMFVFixedClock
import PaperIMFVInterpreterTransfer

/-! Every separately fixed genuine degree d≥2 terminal MFV decision
is independent along the same full proper hierarchy. The lower bound
comes from the actual ordinary variable-exponent countermodel, while
standard truth comes from the actual quadratic evaluator. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedSubpowerDiagonal PaperI.AdviceTheory PaperI.OrdinaryInterpreterTransfer
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
noncomputable section

def FixedMFVIndependent (T : Theory) (d : Nat) : Prop :=
  ¬Provable T (FixedMFVTDec d)∧¬Provable T (.not (FixedMFVTDec d))

theorem fixed_mfv_independent_subtheory (p d : Nat) [Fact p.Prime] (hd:2≤d)
    (T : Theory) (hT:∀ φ,T φ→Provable (theory p subpowerGuards) φ) :
    FixedMFVIndependent T d := by
  have h:=fixed_mfv_every_prime_independent p d hd
  exact ⟨fun r=>h.1 (derives_replace hT r),fun r=>h.2 (derives_replace hT r)⟩

theorem fixed_mfv_anchored_union_independent (p d : Nat) [Fact p.Prime] (hd:2≤d) :
    FixedMFVIndependent (anchoredProperUnion p) d :=
  fixed_mfv_independent_subtheory p d hd _ (anchoredProperUnion_axiom_subpower p)

theorem fixed_mfv_anchored_stage_independent (p a b d : Nat) [Fact p.Prime]
    (ha:0<a) (hab:a<b) (hd:2≤d) :
    FixedMFVIndependent (anchoredStage p a b) d := by
  have h:=fixed_mfv_anchored_union_independent p d hd
  exact ⟨fun r=>h.1 (derives_mono (anchoredStage_in_union p a b ha hab) r),
    fun r=>h.2 (derives_mono (anchoredStage_in_union p a b ha hab) r)⟩

theorem fixed_mfv_bare_stage_independent (a b d : Nat) (ha:0<a) (hab:a<b) (hd:2≤d) :
    FixedMFVIndependent (interpreterStage a b) d := by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  have h:=fixed_mfv_anchored_stage_independent 2 a b d ha hab hd
  have hm:∀ z,interpreterStage a b z→anchoredStage 2 a b z := by
    intro z hz
    rcases hz with hv|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact ⟨fun r=>h.1 (derives_mono hm r),fun r=>h.2 (derives_mono hm r)⟩

theorem fixed_mfv_V0_independent (d : Nat) (hd:2≤d) : FixedMFVIndependent V0.Axiom d := by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  exact fixed_mfv_independent_subtheory 2 d hd _ (fun _ h=>.axiomOf (Or.inl h))

theorem quadratic_mfv_every_prime_independent (p : Nat) [Fact p.Prime] :
    FixedMFVIndependent (theory p subpowerGuards) 2 :=
  fixed_mfv_every_prime_independent p 2 (by decide)

#print axioms fixed_mfv_independent_subtheory
#print axioms fixed_mfv_anchored_union_independent
#print axioms fixed_mfv_anchored_stage_independent
#print axioms fixed_mfv_bare_stage_independent
#print axioms fixed_mfv_V0_independent
#print axioms quadratic_mfv_every_prime_independent
end
end PaperI.MFV
