import Std

-- A certified answer removes its round even when future terms read that reply.
theorem remove_answer {A B : Type} (Early : A → Prop)
    (Pass : A → B → Prop) (Late : A → B → Prop)
    (reply : A → B)
    (h : ∀ a b, Early a ∨ ¬Pass a b ∨ Late a b)
    (cert : ∀ a, ¬Early a → Pass a (reply a)) :
    ∀ a, Early a ∨ Late a (reply a) := by
  intro a
  classical
  by_cases e : Early a
  · exact Or.inl e
  · apply Or.inr
    rcases h a (reply a) with h | h | h
    · exact False.elim (e h)
    · exact False.elim (h (cert a e))
    · exact h

-- If a subdisjunction is proved universally, omitted reply can be a dummy.
theorem dummy_substitution {X Y : Type} (Retained : X → Y → Prop)
    (h : ∀ x y, Retained x y) (dummy : Y) :
    ∀ x, Retained x dummy := fun x => h x dummy

theorem gate_two_round {A : Type} (Pass1 Unsafe2 : A → Prop)
    (h : ∀ a, Pass1 a → Unsafe2 a) :
    ∀ a, ¬Pass1 a ∨ Unsafe2 a := by
  intro a
  classical
  by_cases hp : Pass1 a
  · exact Or.inr (h a hp)
  · exact Or.inl hp

theorem gate_first_only {A : Type} (Prf : A → Prop)
    (Pass : A → Prop) (compiler : ∀ a, Prf a → Pass a)
    (first : ∀ a, ¬Pass a) :
    ∀ a, ¬Prf a := fun a h => first a (compiler a h)

#print axioms remove_answer
#print axioms dummy_substitution
#print axioms gate_two_round
#print axioms gate_first_only
