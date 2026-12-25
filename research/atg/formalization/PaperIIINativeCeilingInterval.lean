import PaperIIINativeCeilingCuts
import GuardedCrossSemanticOrder

namespace ATGPaperIIINativeCeilingInterval
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATG.GuardedResourcePrograms ATGPaperIIINativeCeilingCuts
open ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- Every proper positive single-prime Pareto-resource stage is genuinely
    strictly between bare V0 and literal TV0 in whole-model entailment.
    The two strictness witnesses each realize their entire weaker theory. -/
theorem singlePrime_strict_semantic_interval (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s < 1) :
    (∀ M : Model.{0,0}, Satisfies M TV0Axiom → Satisfies M (closedResourceTheory p s t)) ∧
    (∀ M : Model.{0,0}, Satisfies M (closedResourceTheory p s t) → Satisfies M (closedSeed V0.Axiom)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (closedSeed V0.Axiom) ∧
      ¬Satisfies (hull G) (closedResourceTheory p s t)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (closedResourceTheory p s t) ∧
      ¬Satisfies (hull G) TV0Axiom) := by
  refine ⟨fun M hTV=>closedSeed_satisfies M _ (TV0_bareRealCut M hTV p s t),?_,?_,?_⟩
  · intro M hm
    apply (closedSeed_models_iff M V0.Axiom).mpr
    exact fun z hz=>(closedSeed_models_iff M _).mp hm z (Or.inl hz)
  · obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between (x:=0) le_rfl (ht.trans_le hts) hs.le
    let u:=rate a d/2
    have hu : 0 < u := by dsimp [u];linarith
    have hU : u < rate a d := by dsimp [u];linarith
    obtain ⟨G,hG,n,ss,hnot⟩ := bareRealCut_semantic_omit_opposite_divisor q p (Ne.symm hpq)
      p (Fact.out : p.Prime).pos (dvd_refl p) (s:=u) hu ha hd had hU
    have hV : Satisfies (hull G) V0.Axiom :=
      fun z hz=>(closedSeed_models_iff _ _).mp hG z (Or.inl hz)
    refine ⟨G,(closedSeed_models_iff _ _).mpr hV,?_⟩
    intro hh
    apply hnot
    exact hh _ ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,hr,by simp⟩),rfl⟩ n ss
  · obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between ht.le (hts.trans_lt hs) le_rfl
    obtain ⟨G,hG,n,ss,hnot⟩ := bareRealCut_semantic_omit_opposite_divisor p q hpq
      q (Fact.out : q.Prime).pos (dvd_refl q) (s:=s) ht ha hd had hl
    refine ⟨G,hG,?_⟩
    intro hTV
    apply hnot
    have H := TV0_guarded_native (hull G) hTV a d q ha (Fact.out : q.Prime).pos
    have HT : Satisfies (hull G) (fun z : FullFormula=>z=guardedNativeGrant a d q) := by
      intro z hz
      subst z
      exact H
    exact closedSeed_satisfies _ _ HT _ ⟨_,rfl,rfl⟩ n ss

end
end ATGPaperIIINativeCeilingInterval
#print axioms ATGPaperIIINativeCeilingInterval.singlePrime_strict_semantic_interval
