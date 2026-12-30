import Std

-- Abstract finite algebra and state interface. Implicit row-span algorithm,
-- actual EF proof translation and catalog saturation external mathematics.
theorem boolean_local_product_gf3 : ∀ a b c d x : Fin 3,
    x*x=x → (a+b*x)*(c+d*x)=a*c+(a*d+b*c+b*d)*x := by decide

theorem modus_ponens_violation_gf3 : ∀ a b : Fin 3,
    1-b = (1-(1-a+a*b)) + (1-a)*(1-b) := by decide

theorem terminal_state_factor
    {X Y S K : Type} (state : X → S) (tail : S → Y → K)
    (out : X → Y → K) (factor : ∀ x y, out x y = tail (state x) y)
    {x x' : X} (hs : state x = state x') : ∀ y, out x y = out x' y := by
  intro y
  rw [factor x y, factor x' y, hs]

theorem saturated_vanishing_refutes
    {X K : Type} (one zero : K) (h : one ≠ zero)
    (sat : X → Prop) (derived : (X → K) → Prop)
    (sound : ∀ f, derived f → ∀ x, sat x → f x = zero)
    (refute : derived (fun _ => one)) : ¬ ∃ x, sat x := by
  rintro ⟨x,hx⟩
  exact h (sound _ refute x hx)

#print axioms boolean_local_product_gf3
#print axioms modus_ponens_violation_gf3
#print axioms terminal_state_factor
#print axioms saturated_vanishing_refutes
