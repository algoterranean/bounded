import PaperIIIInterpreterSyntacticEndpoint
import PaperIIIInterpreterStageOrder
import GuardedTwoPrimePowerSpectra
import PaperIIICNBareNative

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open PaperI.Native ATGPaperIIIModNative ATGPaperIIICNBareNative
noncomputable section

/-- The manuscript's actual two-axis source, not the earlier all-fixed
    surrogate: one original B interpreter formula at each baseline index. -/
def mixedCut (p q : Nat) (s t b : ℝ) (z : FullFormula) : Prop :=
  V0.Axiom z ∨
  (∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧ z=guardedNativeGrant a d (p^(k+1))) ∨
  (∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<t ∧ z=guardedNativeGrant a d (q^(k+1))) ∨
  (∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<b ∧ z=BGrant a d)

theorem mixedCut_models_iff (M : Model) (p q : Nat) (s t b : ℝ) :
    Satisfies M (mixedCut p q s t b) ↔ Satisfies M (twoPrimeCut p q s t b) := by
  constructor
  · intro H z hz
    have HV : Satisfies M V0.Axiom := fun w hw=>H w (Or.inl hw)
    rcases hz with hv|hp|hq|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
    · exact HV z hv
    · exact H z (Or.inr (Or.inl hp))
    · exact H z (Or.inr (Or.inr (Or.inl hq)))
    · exact B_native_fixed_grant M HV a d ha
        (H _ (Or.inr (Or.inr (Or.inr ⟨a,d,ha,hd,had,hr,rfl⟩)))) E C hcode
  · intro H z hz
    have HV : Satisfies M V0.Axiom := fun w hw=>H w (Or.inl hw)
    rcases hz with hv|hp|hq|⟨a,d,ha,hd,had,hr,rfl⟩
    · exact HV z hv
    · exact H z (Or.inr (Or.inl hp))
    · exact H z (Or.inr (Or.inr (Or.inl hq)))
    · have HF : Satisfies M (interpreterFixedFamily a d) := by
        intro z hz
        rcases hz with hv|⟨E,C,hcode,rfl⟩
        · exact HV z hv
        · exact H _ (Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩)))
      exact (B_stage_models_iff_fixed_family M a d ha).mpr HF _ (Or.inr rfl)

/-- Exact equality of deductive theories for the two literal presentations,
    for every formula including those with free variables. -/
theorem mixedCut_provable_iff (p q : Nat) (s t b : ℝ) (z : FullFormula) :
    Provable (mixedCut p q s t b) z ↔ Provable (twoPrimeCut p q s t b) z :=
  actual_theory_equivalence (fun M=>mixedCut_models_iff M p q s t b) z

theorem mixedCut_first_power_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (hs:0<s) (hs1:s≤1) (hb:b≤s)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    Provable (mixedCut p q s t b) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  rw [mixedCut_provable_iff]
  exact twoPrime_first_power_spectrum p q hpq k hs hs1 hb ha hd had

theorem mixedCut_second_power_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (ht:0<t) (ht1:t≤1) (hb:b≤t)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    Provable (mixedCut p q s t b) (guardedNativeGrant a d (q^(k+1))) ↔ rate a d<t := by
  rw [mixedCut_provable_iff]
  exact twoPrime_second_power_spectrum p q hpq k ht ht1 hb ha hd had

theorem mixedCut_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t S T b : ℝ} (hs:0<s) (ht:0<t) (hS:0<S) (hT:0<T)
    (hs1:s≤1) (ht1:t≤1) (hS1:S≤1) (hT1:T≤1)
    (hbs:b≤s) (hbt:b≤t) (hbS:b≤S) (hbT:b≤T) :
    (∀ z,Provable (mixedCut p q s t b) z → Provable (mixedCut p q S T b) z) ↔ s≤S ∧ t≤T := by
  simp only [mixedCut_provable_iff]
  exact twoPrime_order p q hpq hs ht hS hT hs1 ht1 hS1 hT1 hbs hbt hbS hbT

/-- General interpreter bottleneck at proper rational rates: no proof of
    the actual single B formula at or above either strict modular cutoff.
    The middle interval remains unresolved. -/
theorem mixedCut_B_bounds (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b : ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (hbs:b≤s) (hbt:b≤t) {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    (rate a d<b → Provable (mixedCut p q s t b) (BGrant a d)) ∧
    (Provable (mixedCut p q s t b) (BGrant a d) → rate a d<min s t) := by
  constructor
  · intro h
    exact .axiomOf (Or.inr (Or.inr (Or.inr ⟨a,d,ha,hd,had,h,rfl⟩)))
  · intro H
    have hB : Provable (twoPrimeCut p q s t b) (BGrant a d) := (mixedCut_provable_iff _ _ _ _ _ _).mp H
    apply (twoPrime_fixed_schema_bounds p q hpq hs ht hs1 ht1 hbs hbt ha hd had).2
    intro E C hc
    apply (literal_complete _ _).mpr
    intro M HM
    have HV : Satisfies M V0.Axiom := fun z hz=>HM z (Or.inl hz)
    exact B_native_fixed_grant M HV a d ha ((literal_complete _ _).mp hB M HM) E C hc

theorem mixedCut_B_equal_baseline (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t : ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    Provable (mixedCut p q s t (min s t)) (BGrant a d) ↔ rate a d<min s t := by
  have H:=mixedCut_B_bounds p q hpq hs ht hs1 ht1 (min_le_left s t) (min_le_right s t) ha hd had
  exact ⟨H.2,H.1⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.mixedCut_models_iff
#print axioms ATGPaperIIIActualMixedCut.mixedCut_provable_iff
#print axioms ATGPaperIIIActualMixedCut.mixedCut_first_power_spectrum
#print axioms ATGPaperIIIActualMixedCut.mixedCut_second_power_spectrum
#print axioms ATGPaperIIIActualMixedCut.mixedCut_order
#print axioms ATGPaperIIIActualMixedCut.mixedCut_B_bounds
#print axioms ATGPaperIIIActualMixedCut.mixedCut_B_equal_baseline
