import PaperIIINativeCeiling
import GuardedBareRealCuts

namespace ATGPaperIIINativeCeilingCuts
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith
open ATGPaperIIICNClosedGuard ATGPaperIIICNBareNative ATGPaperIIIGenericScanSource
open ATGPaperIIINativeCeiling
open ATG.GuardedResourcePrograms

/-- TV0 realizes both actual native axes at every legitimate finite scale. -/
theorem TV0_guarded_native (M : Model) (hTV : Satisfies M TV0Axiom)
    (a d m : Nat) (ha : 0 < a) (hm : 0 < m) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (guardedNativeGrant a d m) := by
  let HV : Satisfies M V0.Axiom := fun z hz=>hTV z (Or.inl hz)
  have h := all_fixed_grants_imply_H M HV m a d hm ha
      (fun E C hp=>TV0_native_fixed_grant M HV hTV a d E C hp)
  exact (closedNativeH_iff_pureNativeH M HV m a d hm).mp h

/-- The actual unaugmented continuum resource theories all have the genuine
    TV0 semantic ceiling, not merely a standard-model or enriched ceiling. -/
theorem TV0_bareRealCut (M : Model) (hTV : Satisfies M TV0Axiom)
    (p : Nat) [Fact p.Prime] (s t : ℝ) : Satisfies M (bareRealCut p s t) := by
  intro z hz n ss
  let HV : Satisfies M V0.Axiom := fun z hz=>hTV z (Or.inl hz)
  rcases hz with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · exact HV _ hv n ss
  · exact TV0_guarded_native M hTV a d _ ha (Nat.pow_pos (Fact.out : p.Prime).pos) n ss
  · exact TV0_native_fixed_grant M HV hTV a d E C hcode n ss

theorem TV0_barePareto_theorems (M : Model) (hTV : Satisfies M TV0Axiom)
    (p : Nat) [Fact p.Prime] (x : ParetoParameter) (z : FullFormula)
    (hz : bareParetoTheory p x z) (n : NEnv M) (s : SEnv M) : Holds M n s z :=
  theorem_sound hz M (TV0_bareRealCut M hTV p _ _) n s

end ATGPaperIIINativeCeilingCuts
#print axioms ATGPaperIIINativeCeilingCuts.TV0_guarded_native
#print axioms ATGPaperIIINativeCeilingCuts.TV0_bareRealCut
#print axioms ATGPaperIIINativeCeilingCuts.TV0_barePareto_theorems
