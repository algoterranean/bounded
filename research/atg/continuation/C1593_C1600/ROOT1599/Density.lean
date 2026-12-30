import Lean
namespace Root1599
theorem support_transport {X : Type} (witness leading residue : X → Prop)
    (h₁ : ∀ x, leading x → residue x)
    (h₂ : ∀ x, residue x → witness x) : ∀ x, leading x → witness x :=
  fun x hx => h₂ x (h₁ x hx)
theorem hidden_recovery {X Y : Type} (fiber : X → Prop) (valid : Y → Prop)
    (recover : X → Y) (sound : ∀ x, fiber x → valid (recover x))
    (x : X) (h : fiber x) : ∃ y, valid y := ⟨recover x, sound x h⟩
theorem block_mass (hitA hitB totalA totalB : Nat)
    (a : hitA ≤ totalA) (b : hitB ≤ totalB) :
      hitA * hitB ≤ totalA * totalB := Nat.mul_le_mul a b
theorem nonzero_fiber {X Y : Type} (f : X → Y → Bool)
    (h : ∀ x, ∃ y, f x y = true) (x : X) :
    ∃ y, f x y = true := h x
#print axioms support_transport
#print axioms hidden_recovery
#print axioms block_mass
#print axioms nonzero_fiber
end Root1599
