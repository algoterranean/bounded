import Std
namespace ATG.BatchCalibration3031

-- Two ordinary verifier branches check a decidable language's two signs.
theorem full_table_correct {X W : Type}
    (L : X → Prop) (V : X → Bool → W → Prop)
    (sound : ∀ x b w, V x b w → (L x ↔ b = true))
    (table : X → Bool) (certs : X → W)
    (checked : ∀ x, V x (table x) (certs x)) :
    ∀ x, L x ↔ table x = true :=
  fun x => sound x _ _ (checked x)

theorem full_search_batch {X W : Type}
    (R : X → W → Prop) (lift : ∀ x, ∃ w, R x w) :
    ∃ table : X → W, ∀ x, R x (table x) := by
  classical
  exact ⟨fun x => Classical.choose (lift x),fun x => Classical.choose_spec (lift x)⟩

theorem table_projects {X W T : Type}
    (R : X → W → Prop) (ValidBatch : T → Prop)
    (projection : T → X → W)
    (sound : ∀ t, ValidBatch t → ∀ x, R x (projection t x))
    (t : T) (h : ValidBatch t) : ∀ x, R x (projection t x) :=
  sound t h

theorem one_missing_forces_failure {X W T : Type}
    (R : X → W → Prop) (ValidBatch : T → Prop)
    (projection : T → X → W)
    (sound : ∀ t, ValidBatch t → ∀ x, R x (projection t x))
    (x : X) (missing : ∀ w, ¬ R x w) : ∀ t, ¬ ValidBatch t :=
  fun t ht => missing _ (sound t ht x)

theorem radix_range (n x : Nat) (h : x < 2^n) :
    2^n ≤ 2^n+x ∧ 2^n+x < 2^(n+1) := by
  rw [Nat.pow_succ]
  omega

theorem radix_injective (n x y : Nat) (h : 2^n+x = 2^n+y) : x=y := by omega

#print axioms full_table_correct
#print axioms full_search_batch
#print axioms table_projects
#print axioms one_missing_forces_failure
#print axioms radix_range
#print axioms radix_injective
end ATG.BatchCalibration3031
