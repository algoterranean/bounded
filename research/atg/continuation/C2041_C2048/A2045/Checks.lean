import Std
namespace A2045
theorem single_coordinate_affine {I : Type} (f : Bool → Bool) (x : I → Bool) (i : I) :
 f (x i) = Bool.xor (f false) (Bool.and (Bool.xor (f false) (f true)) (x i)) := by
  cases hx : x i <;> cases h0 : f false <;> cases h1 : f true <;> simp_all [Bool.xor]
theorem left_inverse_injective {A B : Type} (f : A → B) (g : B → A)
 (h : ∀ a, g (f a) = a) : ∀ a b, f a = f b → a = b := by
  intro a b hab
  rw [← h a, ← h b, hab]
theorem same_schedule_not_same_state :
  ∃ h0 h1 s0 s1 : Nat → Bool, h0 = h1 ∧ s0 ≠ s1 := by
  refine ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => true, rfl, ?_⟩
  intro h
  have hz := congrFun h 0
  contradiction
theorem conditional_equal_steps {A B : Type} (step : A → A) (view : B → A)
 (u v : Nat → B)
 (hu : ∀ t, view (u (t+1)) = step (view (u t)))
 (hv : ∀ t, view (v (t+1)) = step (view (v t)))
 (h : view (u 0) = view (v 0)) : ∀ i, view (u i) = view (v i) := by
  intro i
  induction i with
  | zero => exact h
  | succ i ih => rw [hu i,hv i,ih]
#print axioms single_coordinate_affine
#print axioms left_inverse_injective
#print axioms same_schedule_not_same_state
#print axioms conditional_equal_steps
end A2045
