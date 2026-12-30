import NativeSourceTruth2433
import PaperIIINativeFixedFamilyReverse
import PaperIIIInterpreterEndpoint

/-! The exact single-B proper rational union's negative model, by
literal fixed-family-to-B model transfer (no general Henkin completeness
or standard ordinary UDec equivalence). Local names are definitionally
the archival anchored union/stage; equality to the archived names can
be checked once those wrappers are available. -/
namespace PaperI.Seven.NativeBUnion2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.MonotoneTV0
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIGenericScanGrant ATGPaperIIINativeFixedFamilyReverse
open PaperI.Native PaperI.AdviceTheory PaperI.OrdinaryVerifier
open PaperI.Seven.NativeOldTruth2425 PaperI.Seven.NativeFixedNegative2433
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
noncomputable section

/-- Literal single-interpreter union with the exact same base and
    separately fixed proper positive rational B grants. -/
def AnchoredBUnion (p : Nat) (z : FullFormula) : Prop :=
  FixedPrimeBase p z ∨ ∃ a d, 0<a ∧ a<d ∧ z=BGrant a d

def BareBUnion (z : FullFormula) : Prop :=
  V0.Axiom z ∨ ∃ a d, 0<a ∧ a<d ∧ z=BGrant a d

theorem fixed_union_models_anchored_B (p : Nat) (M : Model)
    (H : Satisfies M (FixedProperUnion p)) :
    Satisfies M (AnchoredBUnion p) := by
  have HV : Satisfies M V0.Axiom := fun z hz => H z (Or.inl (Or.inl hz))
  intro z hz n s
  rcases hz with hb | ⟨a,d,ha,had,rfl⟩
  · exact H z (Or.inl hb) n s
  · apply fixed_family_implies_B M HV a d ha _ n s
    intro E C he n' s'
    exact H _ (Or.inr ⟨a,d,E,C,ha,had,he,rfl⟩) n' s'

theorem actual_B_union_negative_model (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ∃ G : AdviceSeed, G.m=p ∧ Satisfies (hull G) (AnchoredBUnion p) ∧
      ∀ n s, ¬Holds (hull G) n s OrdinaryTDecFormula := by
  obtain ⟨G,hG,hT,hno⟩ := actual_fixed_union_negative_model p q hpq
  exact ⟨G,hG,fixed_union_models_anchored_B p _ hT,hno⟩

theorem actual_B_union_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) : ¬Provable (AnchoredBUnion p) OrdinaryTDecFormula := by
  obtain ⟨G,_,hG,hno⟩ := actual_B_union_negative_model p q hpq
  exact countermodel_nonproof _ hG (fun _ => (hull G).zero) (fun _ => defaultStr G) (hno _ _)

theorem actual_bare_union_truth_nonproof :
    ¬Provable (OldTruthExtension BareBUnion) OrdinaryTDecFormula := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  apply actual_B_union_nonproof 2 3 (by decide)
  apply derives_mono _ h
  intro z hz
  rcases hz with (hv | hg) | ht
  · exact Or.inl (Or.inl hv)
  · exact Or.inr hg
  · exact Or.inl (Or.inr (Or.inl ht))

theorem actual_bare_stage_truth_nonproof (a d : Nat) (ha:0<a) (had:a<d) :
    ¬Provable (OldTruthExtension (interpreterStage a d)) OrdinaryTDecFormula := by
  intro h
  apply actual_bare_union_truth_nonproof
  apply derives_mono _ h
  intro z hz
  rcases hz with (hv | rfl) | ht
  · exact Or.inl (Or.inl hv)
  · exact Or.inl (Or.inr ⟨a,d,ha,had,rfl⟩)
  · exact Or.inr ht

/-- Each actual CN-closed routine hull satisfies the single-B union,
    as a direct semantic consequence of the checked old truth transfer
    and exact fixed-family bridge. -/
theorem old_source_B_union (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) (p : Nat) (hp : 0<p) :
    Satisfies (oldModel U g cl) (AnchoredBUnion p) :=
  fixed_union_models_anchored_B p _ (PaperI.Seven.NativeSourceTruth2433.old_source_fixed_union U g cl p hp)

#print axioms fixed_union_models_anchored_B
#print axioms actual_B_union_negative_model
#print axioms actual_B_union_nonproof
#print axioms actual_bare_union_truth_nonproof
#print axioms actual_bare_stage_truth_nonproof
#print axioms old_source_B_union
end
end PaperI.Seven.NativeBUnion2433
