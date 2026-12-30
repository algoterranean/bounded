import Std
namespace ATG.End3026

-- End-extension length domination via the old all-ones maximum word.
theorem length_dominates (le : X → X → Prop) (len : X → Nat)
    (old : X → Prop) (maxWord : X → X)
    (closed : ∀ x, old x → old (maxWord x))
    (maxBound : ∀ x y, len y ≤ len x → le y (maxWord x))
    (y : X) (above : ∀ x, old x → ¬le y x) :
    ∀ x, old x → len x < len y := by
  intro x hx
  by_cases h : len x < len y
  · exact h
  · exact False.elim (above (maxWord x) (closed x hx) (maxBound x y (by omega)))

-- Local interval preservation is sufficient; no global totality
-- hypothesis in the extension outside the old stage.
theorem old_stage_bounded (old : X → Prop)
    (legal : X → Prop) (Q : X → Z → Prop)
    (oldZ : Z → Prop) (elapsed : Z → Nat)
    (localOld : ∀ f, legal f → old f)
    (oldTotal : ∀ f, old f → legal f → ∃ z, oldZ z ∧ Q f z)
    (cap : Nat) (dom : ∀ z, oldZ z → elapsed z ≤ cap) :
    ∀ f, legal f → ∃ z, Q f z ∧ elapsed z ≤ cap := by
  intro f hf
  obtain ⟨z,hz,hq⟩ := oldTotal f (localOld f hf) hf
  exact ⟨z,hq,dom z hz⟩

-- Any local compiler whose conclusion is excluded by an actual hard
-- stage yields a contradiction to the extension's common bound.
theorem local_extension_impossible (legal : X → Prop) (Q : X → Z → Prop)
    (elapsed : Z → Nat) (cap : Nat) (CorrectCircuit : Prop)
    (compiled : (∀ f, legal f → ∃ z, Q f z ∧ elapsed z ≤ cap) → CorrectCircuit)
    (hard : ¬CorrectCircuit)
    (common : ∀ f, legal f → ∃ z, Q f z ∧ elapsed z ≤ cap) : False :=
  hard (compiled common)


-- Old YES supplies a represented witness; old NO plus strict SAT
-- reflection excludes every new submitted assignment.
theorem reflected_old_sign (Vh : W → Prop) (Vk : Z → Prop)
    (embed : W → Z) (keep : ∀ w, Vh w → Vk (embed w))
    (reflect : (∃ z, Vk z) → ∃ w, Vh w)
    (s : Bool) (oldCorrect : (s=true ∧ ∃ w, Vh w) ∨
      (s=false ∧ ¬∃ w, Vh w)) :
    ∀ z, (s=true ∧ ∃ a, Vk a) ∨ (s=false ∧ ¬Vk z) := by
  intro z
  rcases oldCorrect with h|h
  · obtain ⟨w,hw⟩ := h.2
    exact Or.inl ⟨h.1,embed w,keep w hw⟩
  · exact Or.inr ⟨h.1,fun hz => h.2 (reflect ⟨z,hz⟩)⟩

#print axioms reflected_old_sign

#print axioms length_dominates
#print axioms old_stage_bounded
#print axioms local_extension_impossible
end ATG.End3026
