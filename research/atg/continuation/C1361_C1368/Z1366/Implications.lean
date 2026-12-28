import Lean

theorem total_verifier_classifier {X Y : Type}
    (L : X → Prop) (V : Bool → X → Y → Prop)
    (sound : ∀ b x y, V b x y → (b = true ↔ L x))
    (sel : X → Bool × Y)
    (correct : ∀ x, V (sel x).1 x (sel x).2) :
    ∀ x, (sel x).1 = true ↔ L x :=
  fun x => sound (sel x).1 x (sel x).2 (correct x)

theorem proof_translation_solves {X F W Y P : Type}
    (R : X → Y → Prop) (V : F → W → Prop)
    (g : X → F) (project : X → W → Y)
    (lift : ∀ x w, V (g x) w → R x (project x w))
    (translate : X → P) (assignment : P → W)
    (correct : ∀ x, V (g x) (assignment (translate x))) :
    ∀ x, R x (project x (assignment (translate x))) :=
  fun x => lift x _ (correct x)

theorem independent_bits_not_joint :
    (∃ a b : Bool, a = true ∧ a ≠ b) ∧
    (∃ a b : Bool, b = true ∧ a ≠ b) ∧
    ¬ ((true : Bool) ≠ true) := by
  exact ⟨⟨true,false, rfl, by decide⟩, ⟨false,true,rfl,by decide⟩, by decide⟩

#print axioms total_verifier_classifier
#print axioms proof_translation_solves
#print axioms independent_bits_not_joint
