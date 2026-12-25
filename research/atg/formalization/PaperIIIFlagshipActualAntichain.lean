import PaperIIIInterpreterSyntacticChain
import PaperIIINativeCeilingInterval
import PaperIIIActualKClosedLattice
import PaperIIIActualMixedSpectrum

/-! Full literal single-B version of the manuscript real-cut continuum
antichain, including the exact proof-theoretic strict endpoints. -/
namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATG.MonotoneTV0
open ATGPaperIIINativeCeilingInterval ATGPaperIIIInterpreterSyntacticChain
open scoped Cardinal
noncomputable section

theorem actualK_is_closedResource (M:Model) (p:Nat) (s t:ℝ) :
    Satisfies M (actualKCut p s t) ↔ Satisfies M (closedResourceTheory p s t) :=
  (actualK_models_iff M p s t).trans (closedSeed_models_iff_actual M _).symm

theorem actualK_strict_endpoints (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hts:t≤s) (hs:s<1) :
    ProofStrict V0.Axiom (actualKCut p s t) ∧ ProofStrict (actualKCut p s t) TV0Axiom := by
  obtain ⟨hup,hdown,⟨G,hV,hnotK⟩,⟨H,hK,hnotTV⟩⟩ :=
    ATGPaperIIINativeCeilingInterval.singlePrime_strict_semantic_interval p q hpq ht hts hs
  refine ⟨⟨(proofIncl_iff_models _ _).mpr ?_,?_⟩,
    ⟨(proofIncl_iff_models _ _).mpr ?_,?_⟩⟩
  · intro M hh
    exact (closedSeed_models_iff_actual M _).mp (hdown M ((actualK_is_closedResource M p s t).mp hh))
  · apply models_separate_proofs V0.Axiom (actualKCut p s t) (hull G)
    · exact (closedSeed_models_iff_actual _ _).mp hV
    · exact fun h=>hnotK ((actualK_is_closedResource _ _ _ _).mp h)
  · intro M h
    exact (actualK_is_closedResource M _ _ _).mpr (hup M h)
  · exact models_separate_proofs (actualKCut p s t) TV0Axiom (hull H)
      ((actualK_is_closedResource _ _ _ _).mpr hK) hnotTV

def actualKParetoTheory (p:Nat) (x:ParetoParameter) : Theory :=
  fun z=>Provable (actualKCut p (1-x.val) x.val) z

theorem actualKPareto_inclusion_eq (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (x y:ParetoParameter) :
    (∀ z,actualKParetoTheory p x z→actualKParetoTheory p y z) ↔ x=y := by
  have hx₁:0<x.val:=x.property.1
  have hx₂:x.val<1/3:=x.property.2
  have hy₁:0<y.val:=y.property.1
  have hy₂:y.val<1/3:=y.property.2
  change (∀ z,Provable (actualKCut p (1-x.val) x.val) z→
    Provable (actualKCut p (1-y.val) y.val) z) ↔ x=y
  rw [actualK_order p q hpq hx₁ (by linarith) (by linarith) hy₁ (by linarith) (by linarith)]
  constructor
  · intro h
    apply Subtype.ext
    linarith [h.1,h.2]
  · intro h
    subst y
    exact ⟨le_rfl,le_rfl⟩

theorem actualKPareto_injective (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Function.Injective (actualKParetoTheory p) := by
  intro x y h
  apply (actualKPareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

theorem actualKPareto_continuum (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (actualKParetoTheory p))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq _ (actualKPareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

theorem flagship_actual_K_antichain (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (actualKParetoTheory p))=Cardinal.continuum ∧
    (∀ x y:ParetoParameter,x≠y→
      ¬(∀ z,actualKParetoTheory p x z→actualKParetoTheory p y z) ∧
      ¬(∀ z,actualKParetoTheory p y z→actualKParetoTheory p x z)) ∧
    (∀ x:ParetoParameter,
      ProofStrict V0.Axiom (actualKCut p (1-x.val) x.val) ∧
      ProofStrict (actualKCut p (1-x.val) x.val) TV0Axiom) := by
  refine ⟨actualKPareto_continuum p q hpq,?_,?_⟩
  · intro x y hn
    exact ⟨fun h=>hn ((actualKPareto_inclusion_eq p q hpq x y).mp h),
      fun h=>hn (((actualKPareto_inclusion_eq p q hpq y x).mp h).symm)⟩
  · intro x
    have hx₁:0<x.val:=x.property.1
    have hx₂:x.val<1/3:=x.property.2
    exact actualK_strict_endpoints p q hpq hx₁ (by linarith) (by linarith)

#print axioms actualK_is_closedResource
#print axioms actualK_strict_endpoints
#print axioms actualKPareto_inclusion_eq
#print axioms actualKPareto_injective
#print axioms actualKPareto_continuum
#print axioms flagship_actual_K_antichain
end
end ATGPaperIIIActualMixedCut
