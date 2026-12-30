import Std
namespace ATG.Inverse2932

-- A key decoder is already an inverter if every covering candidate validates
-- an actual verification relation that projects to a preimage.
theorem cover_preimage {X Y W : Type}
    (f : X → Y) (extract : W → X) (Val : Y → W → Prop)
    (menu : Y → List W)
    (sound : ∀ y w, Val y w → f (extract w) = y)
    (cover : ∀ x, ∃ w ∈ menu (f x), Val (f x) w)
    (x : X) : ∃ w ∈ menu (f x), f (extract w) = f x := by
  obtain ⟨w,hw,hv⟩ := cover x
  exact ⟨w,hw,sound _ _ hv⟩

-- In a permutation's fibre, all padding seeds lie in a single class.
-- Normalization given seed is trivial, but a representative from key
-- must recover the unknown preimage.
theorem padded_fibre {X Y T : Type} (f : X → Y)
    (inj : ∀ x x', f x = f x' → x = x')
    (a b : X × T) : f a.1 = f b.1 ↔ a.1 = b.1 := by
  constructor
  · exact inj _ _
  · intro h; rw [h]

theorem normalize_seed {X Y T : Type} (f : X → Y) (t0 : T) (a : X × T) :
    f (a.1,t0).1 = f a.1 := rfl

theorem representative_inverts {X Y T : Type} (f : X → Y) (rep : Y → X × T)
    (valid : ∀ x, f (rep (f x)).1 = f x) :
    ∀ x, (f ∘ (fun y => (rep y).1)) (f x) = f x := by
  intro x
  exact valid x

-- Fixed first NO packet rejects a dummy, not every actual later witness.
theorem repeated_no_fails {Y W : Type} (Val : Y → W → Prop)
    (acceptNo : Y → W → Prop)
    (noExact : ∀ y w, acceptNo y w ↔ ¬ Val y w)
    (y : Y) (dummy real : W) (hd : ¬ Val y dummy) (hr : Val y real) :
    acceptNo y dummy ∧ ¬ acceptNo y real :=
  ⟨(noExact y dummy).2 hd, fun h => (noExact y real).1 h hr⟩

#print axioms cover_preimage
#print axioms padded_fibre
#print axioms normalize_seed
#print axioms representative_inverts
#print axioms repeated_no_fails
end ATG.Inverse2932
