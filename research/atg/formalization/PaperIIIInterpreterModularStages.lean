import PaperIIIInterpreterSyntacticChain
import TV0ActualMod
import PaperIIICNBareNative
import GuardedCrossSemanticOrder

namespace ATGPaperIIIInterpreterModularStages
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareNative
open ATGPaperIIICNBarePadding ATGPaperIIICNClosedGuard ATGPaperIIINativeOnly ATGPaperIIIModTheory ATGPaperIIIModNative
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterStageOrder
open ATGPaperIIIInterpreterSyntacticChain ATG.GuardedResourcePrograms
open PaperI.Native
set_option linter.unusedVariables false
noncomputable section

/-- Bare single-prime guarded lower stage, full modular anchor, and
    upper stage with one actual B grant. No extra true bounded facts. -/
def modLower (p a d : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ z=guardedNativeGrant a d p
def modAnchor (p : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ z=nativeOnly p
def modUpper (p a d : Nat) (z : FullFormula) : Prop :=
  modAnchor p z ∨ z=BGrant a d

theorem lower_model_mono (M : Model) (p a d b e : Nat) (hd : 0<d) (hcross : a*e≤b*d)
    (H : Satisfies M (modLower p b e)) : Satisfies M (modLower p a d) := by
  let HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  intro z hz n s
  rcases hz with hv|rfl
  · exact HV z hv n s
  · intro hg
    exact H _ (Or.inr rfl) n s (literal_guard_order M HV a d b e hd hcross n s hg)

theorem lower_proof_mono (p a d b e : Nat) (hd : 0<d) (hcross : a*e≤b*d) :
    ProofIncl (modLower p a d) (modLower p b e) :=
  (proofIncl_iff_models _ _).mpr (fun M=>lower_model_mono M p a d b e hd hcross)

theorem upper_model_mono (M : Model) (p a d b e : Nat) (hd : 0<d) (hcross : a*e≤b*d)
    (H : Satisfies M (modUpper p b e)) : Satisfies M (modUpper p a d) := by
  let HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl (Or.inl hz))
  intro z hz n s
  rcases hz with hv|rfl
  · exact H _ (Or.inl hv) n s
  · exact B_grant_order M HV a d b e hd hcross (H _ (Or.inr rfl)) n s

theorem upper_proof_mono (p a d b e : Nat) (hd : 0<d) (hcross : a*e≤b*d) :
    ProofIncl (modUpper p a d) (modUpper p b e) :=
  (proofIncl_iff_models _ _).mpr (fun M=>upper_model_mono M p a d b e hd hcross)

theorem anchor_contains_lower (p a d : Nat) : ProofIncl (modLower p a d) (modAnchor p) := by
  apply (proofIncl_iff_models _ _).mpr
  intro M H z hz n s
  rcases hz with hv|rfl
  · exact H _ (Or.inl hv) n s
  · intro _
    exact H _ (Or.inr rfl) n s

theorem lower_one_anchor_models (M : Model) (p : Nat) (hp : 0<p) :
    Satisfies M (modLower p 1 1) ↔ Satisfies M (modAnchor p) := by
  constructor
  · intro H z hz n s
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    rcases hz with hv|rfl
    · exact HV z hv n s
    · obtain ⟨hr,hx,hg⟩:=full_scale_guard M HV s (n 0)
      let nn:=guardEnv (n 0) (suc M (n 0)) hr hx
      have h:=H (guardedNativeGrant 1 1 p) (Or.inr rfl) nn s hg
      exact (nativeOnly_rebase M HV p hp nn n s rfl).mp h
  · intro H z hz n s
    rcases hz with hv|rfl
    · exact H _ (Or.inl hv) n s
    · intro _;exact H _ (Or.inr rfl) n s

theorem lower_one_anchor_proofs (p : Nat) (hp : 0<p) (z : FullFormula) :
    Provable (modLower p 1 1) z ↔ Provable (modAnchor p) z :=
  proofIncl_equiv_models _ _ (fun M=>lower_one_anchor_models M p hp) z

theorem anchor_mod_theory_equiv (M : Model) (p : Nat) (hp : 0<p) :
    Satisfies M (modAnchor p) ↔ Satisfies M (fun z=>V0.Axiom z∨z=MOD p) := by
  constructor
  · intro H z hz n s
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    rcases hz with hv|rfl
    · exact HV z hv n s
    · exact (nativeOnly_iff M HV p hp n s).mp (H _ (Or.inr rfl) n s)
  · intro H z hz n s
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    rcases hz with hv|rfl
    · exact HV z hv n s
    · exact (nativeOnly_iff M HV p hp n s).mpr (H _ (Or.inr rfl) n s)

/-- The manuscript all-separately-fixed positive prime powers are actually
    deductively redundant at the same guarded lower stage. -/
theorem lower_power_provable (p a d k : Nat) (hp : 0<p) :
    Provable (modLower p a d) (guardedNativeGrant a d (p^(k+1))) := by
  apply (literal_complete _ _).mpr
  intro M H
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  have HG : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH p a d) := H _ (Or.inr rfl)
  exact (pureNative_power M HV p k a d hp).mpr HG

theorem lower_contains_B_of_rate (p a d b e : Nat) (hp : 0<p) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hcross : a*e≤b*d) :
    ProofIncl (modLower p a d) (interpreterStage b e) := by
  apply (proofIncl_iff_models _ _).mpr
  intro M H z hz n s
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
  rcases hz with hv|rfl
  · exact HV z hv n s
  · have Hstage:=B_stage_order M a d b e hd hcross H
    have HF := B_stage_entails_fixed_family M a d ha Hstage
    have hfixed:=HF _ (Or.inr ⟨markedCode p,modCode p,modCode_valid p hp,rfl⟩)
    exact actual_fixed_to_guarded M HV p a d hp ha hfixed n s

theorem B_one_upper_endpoint (p : Nat) (hp : 0<p) (z : FullFormula) :
    Provable (modUpper p 1 1) z ↔ Provable TV0Axiom z := by
  apply proofIncl_equiv_models
  intro M
  constructor
  · intro H
    apply (B1_models_iff_TV0 M).mp
    intro z hz n s
    rcases hz with hv|rfl
    · exact H _ (Or.inl (Or.inl hv)) n s
    · exact H _ (Or.inr rfl) n s
  · intro H z hz n s
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    rcases hz with (hv|rfl)|rfl
    · exact HV z hv n s
    · exact TV0_satisfies_nativeOnly (basic_facts M HV s) HV s M H p hp n s
    · exact TV0_BGrant M H 1 1 n s

end
end ATGPaperIIIInterpreterModularStages
#print axioms ATGPaperIIIInterpreterModularStages.lower_model_mono
#print axioms ATGPaperIIIInterpreterModularStages.lower_proof_mono
#print axioms ATGPaperIIIInterpreterModularStages.upper_model_mono
#print axioms ATGPaperIIIInterpreterModularStages.upper_proof_mono
#print axioms ATGPaperIIIInterpreterModularStages.anchor_contains_lower
#print axioms ATGPaperIIIInterpreterModularStages.lower_one_anchor_models
#print axioms ATGPaperIIIInterpreterModularStages.lower_one_anchor_proofs
#print axioms ATGPaperIIIInterpreterModularStages.anchor_mod_theory_equiv
#print axioms ATGPaperIIIInterpreterModularStages.lower_power_provable
#print axioms ATGPaperIIIInterpreterModularStages.lower_contains_B_of_rate
#print axioms ATGPaperIIIInterpreterModularStages.B_one_upper_endpoint
