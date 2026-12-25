import PaperIIIInterpreterModularStages

namespace ATGPaperIIIInterpreterModularOmission
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModTheory ATGPaperIIINativeOnly ATGPaperIIIModNative
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule ATGPaperIIINativeFixedFamilyReverse
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages
open ATG.GuardedResourcePrograms ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open PaperI.Native
noncomputable section
set_option linter.unusedVariables false

theorem base_into_lower (p a d : Nat) : ProofIncl V0.Axiom (modLower p a d) :=
  fun z hz=>derives_mono (fun _ h=>Or.inl h) hz

theorem base_into_upper (p a d : Nat) : ProofIncl V0.Axiom (modUpper p a d) :=
  fun z hz=>derives_mono (fun _ h=>Or.inl (Or.inl h)) hz

theorem base_into_B (a d : Nat) : ProofIncl V0.Axiom (interpreterStage a d) :=
  fun z hz=>derives_mono (fun _ h=>Or.inl h) hz

theorem anchor_into_upper (p a d : Nat) : ProofIncl (modAnchor p) (modUpper p a d) :=
  fun z hz=>derives_mono (fun _ h=>Or.inl h) hz

theorem B_into_upper (p a d : Nat) : ProofIncl (interpreterStage a d) (modUpper p a d) :=
  fun z hz=>derives_mono (fun _ h=>h.elim (fun h=>Or.inl (Or.inl h)) Or.inr) hz

theorem lower_contains_guard (p a d : Nat) : Provable (modLower p a d) (guardedNativeGrant a d p) :=
  .axiomOf (Or.inr rfl)

theorem grant_inclusion_iff (T : Theory) (p a d : Nat) (HV : ProofIncl V0.Axiom T) :
    Provable T (guardedNativeGrant a d p) ↔ ProofIncl (modLower p a d) T := by
  constructor
  · intro H z hz
    apply derives_replace _ hz
    rintro w (hv|rfl)
    · exact HV _ (.axiomOf hv)
    · exact H
  · intro H;exact H _ (lower_contains_guard p a d)

theorem anchor_inclusion_iff (T : Theory) (p : Nat) (HV : ProofIncl V0.Axiom T) :
    Provable T (nativeOnly p) ↔ ProofIncl (modAnchor p) T := by
  constructor
  · intro H z hz
    apply derives_replace _ hz
    rintro w (hv|rfl)
    · exact HV _ (.axiomOf hv)
    · exact H
  · intro H;exact H _ (.axiomOf (Or.inr rfl))

/-- All actual upper-source models already satisfy the genuine bare J
    stage: native prime anchor and one exact B grant. -/
theorem upperAug_to_modUpper (M : Model) (p a d : Nat) (ha : 0<a)
    (H : Satisfies M (upperAug p a d)) : Satisfies M (modUpper p a d) := by
  have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl (Or.inl hz))
  have hFixed : ∀ E C,parseMarked .search E=some C→
      ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant a d E C) :=
    fun E C hp=>H _ (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hp,rfl⟩))))
  intro z hz n s
  rcases hz with (hv|rfl)|rfl
  · exact HV z hv n s
  · exact H _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨0,by simp⟩)))) n s
  · exact fixed_family_implies_B M HV a d ha hFixed n s

theorem upper_omit_opposite_guard_proper (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e) (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (modUpper p a d) (guardedNativeGrant b e q) := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩:=augmented_omission_seed p q hpq ha hd he hab hb
  let HV:=actual_satisfies_V0 G
  have hModel:=upperAug_to_modUpper (hull G) p a d ha hsource
  have hq := (Fact.out : q.Prime).pos
  have homit:=actual_omit_guardedModGrant G b e (a*e+2*b*d) (3*d*e) q hq hL hhost hguard hfail
  apply countermodel_nonproof _ hModel (targetEnv G (a*e+2*b*d) (3*d*e) q) (fun _=>inputStr G)
  intro H
  apply homit
  intro hg
  exact (nativeOnly_iff _ HV q hq _ _).mp (H hg)

/-- Distinct prime J stage at a proper positive resource cannot prove
    any opposite-prime guarded grant at a strictly greater scale,
    including the full-scale endpoint. -/
theorem upper_omit_opposite_guard (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b≤e) :
    ¬Provable (modUpper p a d) (guardedNativeGrant b e q) := by
  by_cases h : b<e
  · exact upper_omit_opposite_guard_proper p q hpq ha hd he hab h
  · have hEq : b=e := by omega
    subst b
    have had : a<d := by
      by_contra! h
      have hh:=Nat.mul_le_mul_right e h
      rw [Nat.mul_comm d e] at hh
      omega
    have hcross : a*(2*d)<(a+d)*d := by
      have hh:=Nat.mul_lt_mul_of_pos_right had hd
      rw [Nat.mul_comm 2 d,←Nat.mul_assoc,Nat.add_mul];omega
    have hcross' : (a+d)*e≤e*(2*d) := by
      rw [Nat.add_mul,Nat.mul_comm e (2*d),Nat.mul_assoc]
      have hh:=Nat.mul_le_mul_right e had.le
      omega
    intro HP
    have HI := (grant_inclusion_iff (modUpper p a d) q e e (base_into_upper p a d)).mp HP
    exact upper_omit_opposite_guard_proper p q hpq ha hd (by omega) hcross (by omega)
      (HI _ (lower_proof_mono q (a+d) (2*d) e e (by omega) hcross' _ (lower_contains_guard q _ _)))

/-- Even the full modular anchor of p omits every positive guarded native
    opposite-prime grant, no matter how small the target rational scale. -/
theorem anchor_omit_opposite_guard (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a≤d) :
    ¬Provable (modAnchor p) (guardedNativeGrant a d q) := by
  have hcross : a*d<a*(2*d) := by
    have hh := Nat.mul_pos ha hd
    rw [Nat.mul_comm 2 d,←Nat.mul_assoc];omega
  intro H
  exact upper_omit_opposite_guard p q hpq ha (by omega) hd hcross had
    (anchor_into_upper p a (2*d) _ H)

theorem upper_omit_opposite_anchor (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    ¬Provable (modUpper p a d) (nativeOnly q) := by
  intro H
  have HI:ProofIncl (modAnchor q) (modUpper p a d) :=
    (anchor_inclusion_iff _ q (base_into_upper p a d)).mp H
  exact upper_omit_opposite_guard p q hpq ha hd (by decide : 0<1) (by simp;omega) (Nat.le_refl 1)
    (HI _ (anchor_contains_lower q 1 1 _ (lower_contains_guard q 1 1)))

end
end ATGPaperIIIInterpreterModularOmission
#print axioms ATGPaperIIIInterpreterModularOmission.base_into_lower
#print axioms ATGPaperIIIInterpreterModularOmission.base_into_upper
#print axioms ATGPaperIIIInterpreterModularOmission.base_into_B
#print axioms ATGPaperIIIInterpreterModularOmission.anchor_into_upper
#print axioms ATGPaperIIIInterpreterModularOmission.B_into_upper
#print axioms ATGPaperIIIInterpreterModularOmission.lower_contains_guard
#print axioms ATGPaperIIIInterpreterModularOmission.grant_inclusion_iff
#print axioms ATGPaperIIIInterpreterModularOmission.anchor_inclusion_iff
#print axioms ATGPaperIIIInterpreterModularOmission.upperAug_to_modUpper
#print axioms ATGPaperIIIInterpreterModularOmission.upper_omit_opposite_guard_proper
#print axioms ATGPaperIIIInterpreterModularOmission.upper_omit_opposite_guard
#print axioms ATGPaperIIIInterpreterModularOmission.anchor_omit_opposite_guard
#print axioms ATGPaperIIIInterpreterModularOmission.upper_omit_opposite_anchor
