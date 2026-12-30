import Std

namespace L1846

theorem separator_glue {V : Type} (A B : V → Prop) [DecidablePred A]
    (u v : V → Bool) (agree : ∀ x, A x → B x → u x = v x) :
    ∃ w : V → Bool, (∀ x, A x → w x = u x) ∧ (∀ x, B x → w x = v x) := by
  refine ⟨fun x => if A x then u x else v x, ?_, ?_⟩
  · intro x h
    simp [h]
  · intro x h
    by_cases ha : A x
    · simpa [ha] using agree x ha h
    · simp [ha]

-- A stable common support row has a checked rel lift in every actual alias.
theorem stable_lift {Alias I B W : Type} (U : I → B → Prop)
    (T : Alias → I → B → Prop) (rel : Alias → I → B → W → Prop)
    (sel : Alias → I → B → W)
    (covers : ∀ a i b, U i b → T a i b)
    (lifts : ∀ a i b, T a i b → rel a i b (sel a i b))
    (b : B) (sol : ∀ i, U i b) : ∀ a i, rel a i b (sel a i b) := by
  intro a i
  exact lifts a i b (covers a i b (sol i))

-- Local lifts attach to the SAME boundary, and the verified decoder sees only it.
theorem actual_profile {Alias I B W Q : Type}
    (U : I → B → Prop) (T : Alias → I → B → Prop)
    (rel : Alias → I → B → W → Prop) (sel : Alias → I → B → W)
    (Obs : Alias → B → (I → W) → Q) (out : B → Q)
    (covers : ∀ a i b, U i b → T a i b)
    (lifts : ∀ a i b, T a i b → rel a i b (sel a i b))
    (valid : ∀ a b xs, (∀ i, rel a i b (xs i)) → Obs a b xs = out b)
    (b : B) (sol : ∀ i, U i b) (a a' : Alias) :
    Obs a b (fun i => sel a i b) = Obs a' b (fun i => sel a' i b) := by
  have h := stable_lift U T rel sel covers lifts b sol
  exact (valid a b _ (h a)).trans (valid a' b _ (h a')).symm

-- Exact rel support accounting; a full solution cannot be lost by projection.
theorem project {I B W : Type} (rel : I → B → W → Prop)
    (b : B) (w : I → W) (h : ∀ i, rel i b (w i)) :
    ∀ i, ∃ x, rel i b x := fun i => ⟨w i, h i⟩

-- Pointwise product domination accumulates local leakage multiplicatively.
theorem product_bound (q₁ q₂ u₁ u₂ c₁ c₂ : Nat)
    (h₁ : q₁ ≤ c₁ * u₁) (h₂ : q₂ ≤ c₂ * u₂) :
    q₁ * q₂ ≤ (c₁ * c₂) * (u₁ * u₂) := by
  calc
    q₁ * q₂ ≤ (c₁ * u₁) * (c₂ * u₂) := Nat.mul_le_mul h₁ h₂
    _ = (c₁ * c₂) * (u₁ * u₂) := by ac_rfl

#print axioms separator_glue
#print axioms stable_lift
#print axioms actual_profile
#print axioms project
#print axioms product_bound
end L1846
