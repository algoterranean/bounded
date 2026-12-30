import NativeBUnion2433
import GuardedUpperChain

/-! Direct semantic inheritance for the exact literal weak hierarchy.
The chosen old-language premise is the actual anchored single-B union.
These definitions reproduce the archival stages, without importing their
separate strictness/Henkin/UDec-independent theorem paths. -/
namespace PaperI.Seven.NativeWeakStages2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATGPaperIIINativeOnly
open PaperI.AdviceTheory PaperI.OrdinaryVerifier
open PaperI.Seven.NativeOldTruth2425 PaperI.Seven.NativeFixedNegative2433 PaperI.Seven.NativeBUnion2433
noncomputable section

def AnchoredStage (p a d : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ TrueOldBoundedAxiom z ∨
    (∃ e : Nat,z=nativeOnly (p^(e+1))) ∨ z=BGrant a d

def ModAnchor (p : Nat) (z : FullFormula) : Prop := V0.Axiom z ∨ z=nativeOnly p
def ModLower (p a d : Nat) (z : FullFormula) : Prop := V0.Axiom z ∨ z=guardedNativeGrant a d p
def ModUpper (p a d : Nat) (z : FullFormula) : Prop := ModAnchor p z ∨ z=BGrant a d
def FullPrimeLower (p a d : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ ∃ e : Nat,z=guardedNativeGrant a d (p^(e+1))

/-- One semantic transfer result for precisely the actual stage axioms,
including optional true old bounded matrix augmentations. -/
theorem anchored_B_models_covered (p : Nat) (M : Model)
    (H : Satisfies M (AnchoredBUnion p)) :
    Satisfies M (OldTruthExtension V0.Axiom) ∧
    Satisfies M (OldTruthExtension BareBUnion) ∧
    (∀ a d, 0<a → a<d → Satisfies M (OldTruthExtension (interpreterStage a d))) ∧
    Satisfies M (FixedPrimeBase p) ∧
    Satisfies M (OldTruthExtension (ModAnchor p)) ∧
    (∀ a d, Satisfies M (OldTruthExtension (ModLower p a d)) ∧
      Satisfies M (OldTruthExtension (FullPrimeLower p a d))) ∧
    (∀ a d, 0<a → a<d → Satisfies M (OldTruthExtension (ModUpper p a d)) ∧
      Satisfies M (AnchoredStage p a d)) := by
  have HV : Satisfies M V0.Axiom := fun z hz => H z (Or.inl (Or.inl hz))
  have HT : Satisfies M TrueOldBoundedAxiom := fun z hz => H z (Or.inl (Or.inr (Or.inl hz)))
  have HB : Satisfies M (FixedPrimeBase p) := fun z hz => H z (Or.inl hz)
  have HP (e : Nat) (n : NEnv M) (s : SEnv M) :
      Holds M n s (nativeOnly (p^(e+1))) := H _ (Or.inl (Or.inr (Or.inr ⟨e,rfl⟩))) n s
  have HP0 (n : NEnv M) (s : SEnv M) : Holds M n s (nativeOnly p) := by
    simpa using HP 0 n s
  have HG (a d : Nat) (ha : 0<a) (had : a<d) (n : NEnv M) (s : SEnv M) :
      Holds M n s (BGrant a d) := H _ (Or.inr ⟨a,d,ha,had,rfl⟩) n s
  refine ⟨?_,?_,?_,HB,?_,?_,?_⟩
  · intro z hz n s
    exact hz.elim (fun h => HV z h n s) (fun h => HT z h n s)
  · intro z hz n s
    rcases hz with (hv | ⟨a,d,ha,had,rfl⟩) | ht
    · exact HV z hv n s
    · exact HG a d ha had n s
    · exact HT z ht n s
  · intro a d ha had z hz n s
    rcases hz with (hv | rfl) | ht
    · exact HV z hv n s
    · exact HG a d ha had n s
    · exact HT z ht n s
  · intro z hz n s
    rcases hz with (hv | rfl) | ht
    · exact HV z hv n s
    · exact HP0 n s
    · exact HT z ht n s
  · intro a d
    constructor
    · intro z hz n s
      rcases hz with (hv | rfl) | ht
      · exact HV z hv n s
      · intro _
        exact HP0 n s
      · exact HT z ht n s
    · intro z hz n s
      rcases hz with (hv | ⟨e,rfl⟩) | ht
      · exact HV z hv n s
      · intro _
        exact HP e n s
      · exact HT z ht n s
  · intro a d ha had
    constructor
    · intro z hz n s
      rcases hz with ((hv | rfl) | rfl) | ht
      · exact HV z hv n s
      · exact HP0 n s
      · exact HG a d ha had n s
      · exact HT z ht n s
    · intro z hz n s
      rcases hz with hv | ht | ⟨e,rfl⟩ | rfl
      · exact HV z hv n s
      · exact HT z ht n s
      · exact HP e n s
      · exact HG a d ha had n s

/-- Both proof directions transfer to an actual family of literal
    weak stages once a model of the anchored B union for each sign exists.
    Here the negative sign is already constructed unconditionally below. -/
def AllCoveredNonproof (p : Nat) (f : FullFormula) : Prop :=
    ¬Provable (AnchoredBUnion p) f ∧
    ¬Provable (OldTruthExtension V0.Axiom) f ∧
    ¬Provable (OldTruthExtension BareBUnion) f ∧
    (∀ a d, 0<a → a<d → ¬Provable (OldTruthExtension (interpreterStage a d)) f) ∧
    ¬Provable (FixedPrimeBase p) f ∧
    ¬Provable (OldTruthExtension (ModAnchor p)) f ∧
    (∀ a d, ¬Provable (OldTruthExtension (ModLower p a d)) f ∧
      ¬Provable (OldTruthExtension (FullPrimeLower p a d)) f) ∧
    (∀ a d, 0<a → a<d → ¬Provable (OldTruthExtension (ModUpper p a d)) f ∧
      ¬Provable (AnchoredStage p a d) f)

theorem covered_nonproof_model (p : Nat) (f : FullFormula) (M : Model)
    (H : Satisfies M (AnchoredBUnion p)) (n : NEnv M) (s : SEnv M)
    (hf : ¬Holds M n s f) : AllCoveredNonproof p f := by
  obtain ⟨hv,hbare,hstage,hbase,hmod,hlower,hupper⟩ := anchored_B_models_covered p M H
  refine ⟨countermodel_nonproof M H n s hf,
    countermodel_nonproof M hv n s hf, countermodel_nonproof M hbare n s hf,
    fun a d ha had => countermodel_nonproof M (hstage a d ha had) n s hf,
    countermodel_nonproof M hbase n s hf, countermodel_nonproof M hmod n s hf,
    fun a d => ⟨countermodel_nonproof M (hlower a d).1 n s hf,
      countermodel_nonproof M (hlower a d).2 n s hf⟩,?_⟩
  exact fun a d ha had => ⟨countermodel_nonproof M (hupper a d ha had).1 n s hf,
    countermodel_nonproof M (hupper a d ha had).2 n s hf⟩

/-- The genuine mixed-characteristic native model refutes the exact
ordinary terminal sentence over ALL explicitly covered proper weak stages.
No PneqNP or PCM or IO-US premise is needed for this polarity. -/
theorem all_covered_negative (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    AllCoveredNonproof p OrdinaryTDecFormula := by
  obtain ⟨G,_,hG,hno⟩ := actual_B_union_negative_model p q hpq
  exact covered_nonproof_model p _ _ hG (fun _ => (hull G).zero) (fun _ => defaultStr G) (hno _ _)

#print axioms anchored_B_models_covered
#print axioms covered_nonproof_model
#print axioms all_covered_negative
end
end PaperI.Seven.NativeWeakStages2433
