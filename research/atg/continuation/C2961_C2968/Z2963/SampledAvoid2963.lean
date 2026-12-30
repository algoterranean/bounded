import Std
namespace SampledAvoid2963

/- These kernels verify finite structural implications only. Density,
   PR runtime, cryptographic reductions and nonstandard models are external. -/
theorem avoid_candidate {X Y Z : Type} (C : X → Y) (R : Y → Z)
    (valid : Z → Prop) (reduction : ∀ y, (∀ x, C x ≠ y) → valid (R y))
    (y : Y) (missing : ∀ x, C x ≠ y) : valid (R y) :=
  reduction y missing

/- An equal-hash inversion either returns the original x or is a collision. -/
theorem inversion_split {X Y : Type} [DecidableEq X] (h : X → Y)
    (x x' : X) (accepted : h x' = h x) :
    x' = x ∨ (x' ≠ x ∧ h x' = h x) := by
  by_cases he : x' = x
  · exact Or.inl he
  · exact Or.inr ⟨he, accepted⟩

/- For a fixed key and inverter randomness, h is injective on the
   exact-recovery inputs. Hence #exact recovery ≤ #hash outputs. -/
theorem exact_recovery_injective {X Y : Type} (h : X → Y) (g : Y → X)
    (x x' : X) (hx : g (h x) = x) (hx' : g (h x') = x')
    (same : h x = h x') : x = x' := by
  rw [← hx, ← hx', same]

/- A semantic successful candidate need not be verifiable. If a packed
   mask is exact on represented counterexamples and selects a valid
   unmarked row, its entire universal obligation holds in the hull. -/
theorem selected_unmarked {I U Z : Type} (candidate : I → U)
    (bad : I → Bool) (legal : U → Prop) (R : U → Z → Prop)
    (mark : ∀ i z, ¬ R (candidate i) z → bad i = true)
    (i : I) (ok : legal (candidate i)) (empty : bad i = false) :
    ∃ y, legal y ∧ ∀ z, R y z := by
  refine ⟨candidate i, ok, ?_⟩
  intro z
  apply Classical.byContradiction
  intro h
  have h' := mark i z h
  rw [empty] at h'
  contradiction

#print axioms avoid_candidate
#print axioms inversion_split
#print axioms exact_recovery_injective
#print axioms selected_unmarked
end SampledAvoid2963
