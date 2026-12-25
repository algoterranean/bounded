import PaperIIIActualMixedLogic

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms
noncomputable section

/-- Negative requests are allowed AT the open cut, and positive and negative
    requests remain strictly ordered within each characteristic. -/
def AxisCutCompatible (s:ℝ) (A B:Finset Probe) : Prop :=
  (∀ y∈B,s≤y.rate) ∧ (∀ x∈A,∀ y∈B,x.rate<y.rate)

/-- Genuine compactness now makes the rational equality boundary available
    for arbitrary finite modular truth patterns over the actual B source.
    The context signs share one model and one environment. -/
theorem mixedCut_finite_pattern (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (hbs:b≤s) (hbt:b≤t)
    (A₁ B₁ A₂ B₂:Finset Probe)
    (H₁:AxisCutCompatible s A₁ B₁) (H₂:AxisCutCompatible t A₂ B₂) :
    ∃ M:Model.{0,0},Satisfies M (mixedCut p q s t b) ∧ ∃ n ss,
      (∀ z∈A₁,Holds M n ss (z.sentence p)) ∧
      (∀ z∈B₁,¬Holds M n ss (z.sentence p)) ∧
      (∀ z∈A₂,Holds M n ss (z.sentence q)) ∧
      (∀ z∈B₂,¬Holds M n ss (z.sentence q)) := by
  classical
  let Γ:List FullFormula :=
    A₁.toList.map (Probe.sentence p) ++
    B₁.toList.map (fun z=>.not (z.sentence p)) ++
    A₂.toList.map (Probe.sentence q) ++
    B₂.toList.map (fun z=>.not (z.sentence q))
  have H:∃ M:Model.{0,0},Satisfies M (closedTwoPrime p q s t b) ∧
      ∃ n ss,ContextHolds M n ss Γ := by
    apply (literal_context_model_compactness _ Γ).mpr
    intro L hL
    obtain ⟨S,T,hS,hT,hsS,htT,hL'⟩:=mixed_finite_support_shrink p q hs ht hbs hbt L hL
    have H₁':AxisCompatible S A₁ B₁ :=
      ⟨fun y hy=>hsS.trans_le (H₁.1 y hy),H₁.2⟩
    have H₂':AxisCompatible T A₂ B₂ :=
      ⟨fun y hy=>htT.trans_le (H₂.1 y hy),H₂.2⟩
    obtain ⟨M,HM,⟨w⟩,hA₁,hB₁,hA₂,hB₂⟩:=
      finite_twoPrime_pattern p q hpq hS.le hT.le (hsS.trans_le hs1)
        (htT.trans_le ht1) (min_le_left S T) (min_le_right S T)
        A₁ B₁ A₂ B₂ H₁' H₂'
    refine ⟨M,fun z hz=>HM z (hL' z hz),fun _=>M.zero,fun _=>w,?_⟩
    intro f hf
    simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList] at hf
    rcases hf with (((⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)
    · exact hA₁ z hz _ _
    · exact hB₁ z hz _ _
    · exact hA₂ z hz _ _
    · exact hB₂ z hz _ _
  obtain ⟨M,HM,n,ss,hΓ⟩:=H
  refine ⟨M,(mixedCut_models_closed M p q s t b).mpr HM,n,ss,?_,?_,?_,?_⟩
  · intro z hz
    exact hΓ _ (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inl ⟨z,hz,rfl⟩)))
  · intro z hz
    exact hΓ (.not (z.sentence p)) (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inr ⟨z,hz,rfl⟩)))
  · intro z hz
    exact hΓ _ (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inr ⟨z,hz,rfl⟩))
  · intro z hz
    exact hΓ (.not (z.sentence q)) (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inr ⟨z,hz,rfl⟩)

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.mixedCut_finite_pattern
