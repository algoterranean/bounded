import Std
namespace ATG.HardWindows3019

-- Logical interface: local physical elapsed collection produces a circuit
-- meeting Search at the SAME stage, not a different solver or another stage.
theorem noCollect_at_hard_stage {S C : Type}
    (Paid : S → Prop) (Fits : S → C → Prop) (Search : S → C → Prop)
    (Cover : S → Prop)
    (compile : ∀ s, Cover s → ∃ c, Fits s c ∧ Search s c)
    (hard : ∀ s c, Paid s → Fits s c → ¬ Search s c) :
    ∀ s, Paid s → ¬ Cover s := by
  intro s hp hc
  obtain ⟨c,hf,hs⟩ := compile s hc
  exact hard s c hp hf hs

-- Every represented paid stage is an obstruction, not only a polynomially
-- selected target. Either a hard stage exists or every stage misses the guard.
theorem cofinality_or_failure {S C : Type}
    (Paid : S → Prop) (Fits Search : S → C → Prop) (Cover : S → Prop)
    (compile : ∀ s, Cover s → ∃ c, Fits s c ∧ Search s c)
    (hard : ∀ s c, Paid s → Fits s c → ¬ Search s c) :
    (∀ s, ¬ Paid s) ∨ ∃ s, Paid s ∧ ¬ Cover s := by
  classical
  by_cases h : ∃ s, Paid s
  · right
    obtain ⟨s,hp⟩ := h
    exact ⟨s,hp, noCollect_at_hard_stage Paid Fits Search Cover compile hard s hp⟩
  · left
    exact fun s hp => h ⟨s,hp⟩

-- Strongest local cofinality statement: at every stage above the true
-- bounded lower-bound guard, every represented elapsed bound is exceeded.
theorem elapsed_cofinal_at_all_hard_stages {S F W Z B C : Type}
    (Paid : S → Prop) (Fits Search : S → C → Prop)
    (Legal : S → F → Prop) (Q : F → W → Z → Prop)
    (Below : Z → B → Prop) (dummy : W)
    (total : ∀ s f, Legal s f → ∃ z, Q f dummy z)
    (compile : ∀ s, (∃ b, ∀ f, Legal s f → ∃ z, Q f dummy z ∧ Below z b) →
        ∃ c, Fits s c ∧ Search s c)
    (hard : ∀ s c, Paid s → Fits s c → ¬ Search s c) :
    ∀ s, Paid s → ∀ b, ∃ f z, Legal s f ∧ Q f dummy z ∧ ¬ Below z b := by
  classical
  intro s hp b
  apply Classical.byContradiction
  intro hn
  have hc : ∃ b, ∀ f, Legal s f → ∃ z, Q f dummy z ∧ Below z b := by
    refine ⟨b, ?_⟩
    intro f hf
    obtain ⟨z,hz⟩ := total s f hf
    have hb : Below z b := by
      apply Classical.byContradiction
      intro hb
      exact hn ⟨f,z,hf,hz,hb⟩
    exact ⟨z,hz,hb⟩
  obtain ⟨c,hf,hs⟩ := compile s hc
  exact hard s c hp hf hs

-- A sufficient length-cofinality assumption needs no uniform choice of
-- paid stage; collection only at one such stage is already impossible.
theorem total_collection_blocks_solver {S C : Type}
    (Paid : S → Prop) (Fits Search : S → C → Prop) (Cover : S → Prop)
    (compile : ∀ s, Cover s → ∃ c, Fits s c ∧ Search s c)
    (hard : ∀ s c, Paid s → Fits s c → ¬ Search s c)
    (hasPaid : ∃ s, Paid s) (allCover : ∀ s, Cover s) : False := by
  obtain ⟨s,hp⟩ := hasPaid
  exact noCollect_at_hard_stage Paid Fits Search Cover compile hard s hp (allCover s)

#print axioms noCollect_at_hard_stage
#print axioms cofinality_or_failure
#print axioms elapsed_cofinal_at_all_hard_stages
#print axioms total_collection_blocks_solver
end ATG.HardWindows3019
