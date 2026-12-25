import PaperIIIActualMixedCut
import GuardedBareRealCuts
import GuardedDivisorSpectra

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open PaperI.Native ATGPaperIIIModNative
noncomputable section

/-- Literal K_p(s,t): all fixed prime powers below s and the original
    single B interpreter below t, with bare V0 and no extra true facts. -/
def actualKCut (p:Nat) (s t:ℝ) (z:FullFormula) : Prop :=
  V0.Axiom z ∨
  (∃ a d k:Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧
    z=guardedNativeGrant a d (p^(k+1))) ∨
  (∃ a d:Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<t ∧ z=BGrant a d)

theorem actualK_models_iff (M:Model) (p:Nat) (s t:ℝ) :
    Satisfies M (actualKCut p s t) ↔ Satisfies M (bareRealCut p s t) := by
  constructor
  · intro H z hz
    have HV:Satisfies M V0.Axiom:=fun w hw=>H w (Or.inl hw)
    rcases hz with hv|hp|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
    · exact HV z hv
    · exact H z (Or.inr (Or.inl hp))
    · exact B_native_fixed_grant M HV a d ha
        (H _ (Or.inr (Or.inr ⟨a,d,ha,hd,had,hr,rfl⟩))) E C hcode
  · intro H z hz
    have HV:Satisfies M V0.Axiom:=fun w hw=>H w (Or.inl hw)
    rcases hz with hv|hp|⟨a,d,ha,hd,had,hr,rfl⟩
    · exact HV z hv
    · exact H z (Or.inr (Or.inl hp))
    · have HF:Satisfies M (interpreterFixedFamily a d):=by
        intro z hz
        rcases hz with hv|⟨E,C,hcode,rfl⟩
        · exact HV z hv
        · exact H _ (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩))
      exact (B_stage_models_iff_fixed_family M a d ha).mpr HF _ (Or.inr rfl)

theorem actualK_provable_iff (p:Nat) (s t:ℝ) (z:FullFormula) :
    Provable (actualKCut p s t) z↔Provable (bareRealCut p s t) z :=
  actual_theory_equivalence (fun M=>actualK_models_iff M p s t) z

theorem actualK_power_spectrum (p:Nat) [Fact p.Prime] (k:Nat)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1)
    {a d:Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    Provable (actualKCut p s t) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  rw [actualK_provable_iff]
  exact bareRealCut_primePower_spectrum p k ht hst hs ha hd had

theorem actualK_B_spectrum (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) {a d:Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    Provable (actualKCut p s t) (BGrant a d) ↔ rate a d<t := by
  constructor
  · intro HP
    have HB:Provable (bareRealCut p s t) (BGrant a d):=(actualK_provable_iff p s t _).mp HP
    have hq := (Fact.out : q.Prime).pos
    have H:Provable (bareRealCut p s t) (fixedPrefixGrant a d (markedCode q) (modCode q)) := by
      apply (literal_complete _ _).mpr
      intro M HM
      have HV:Satisfies M V0.Axiom:=fun z hz=>HM z (Or.inl hz)
      exact B_native_fixed_grant M HV a d ha ((literal_complete _ _).mp HB M HM)
        (markedCode q) (modCode q) (modCode_valid q hq)
    exact (bareRealCut_fixed_spectrum p q hpq ht hst hs ha hd had).mp H
  · intro h
    exact .axiomOf (Or.inr (Or.inr ⟨a,d,ha,hd,had,h,rfl⟩))

theorem actualK_order (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t S T:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1)
    (hT:0<T) (hST:T≤S) (hS:S<1) :
    (∀ z,Provable (actualKCut p s t) z → Provable (actualKCut p S T) z) ↔ s≤S ∧ t≤T := by
  simp only [actualK_provable_iff]
  exact bareRealCut_order p q hpq ht hst hs hT hST hS

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.actualK_models_iff
#print axioms ATGPaperIIIActualMixedCut.actualK_provable_iff
#print axioms ATGPaperIIIActualMixedCut.actualK_power_spectrum
#print axioms ATGPaperIIIActualMixedCut.actualK_B_spectrum
#print axioms ATGPaperIIIActualMixedCut.actualK_order
