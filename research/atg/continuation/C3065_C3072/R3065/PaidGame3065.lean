import Std
namespace R3065
variable {E A B C D : Type}
def Pass (legal : E → Prop) (q1 : E → A → B → Prop)
    (q2 : E → C → D → Prop) (e : E) (a : A) (b : B) (c : C) (d : D) :=
  legal e ∧ q1 e a b ∧ q2 e c d

theorem mismatch_of_no_pass (legal : E → Prop) (q1 : E → A → B → Prop)
    (q2 : E → C → D → Prop) (w1 : E → A) (w2 : E → B → C)
    (h : ∀ e b d, ¬ Pass legal q1 q2 e (w1 e) b (w2 e b) d)
    {e : E} {a : A} {b : B} {c : C} {d : D}
    (hp : Pass legal q1 q2 e a b c d) :
    a ≠ w1 e ∨ c ≠ w2 e b := by
  classical
  by_cases h1 : a = w1 e
  · by_cases h2 : c = w2 e b
    · subst a; subst c
      exact False.elim (h e b d hp)
    · exact Or.inr h2
  · exact Or.inl h1

theorem reduce_later_query (w1 : E → A) (w2 : E → B → C)
    (e : E) (a : A) (b : B)
    (h : a ≠ w1 e ∨ w2 e b ≠ w2 e b) : a ≠ w1 e := by
  rcases h with h | h
  · exact h
  · exact False.elim (h rfl)

theorem reduction_final (w1 : E → A) (e : E)
    (h : w1 e ≠ w1 e) : False := h rfl

theorem genuine_legal_solver_wins (legal : E → Prop) (q1 : E → A → B → Prop)
    (q2 : E → C → D → Prop) (e : E) (he : legal e)
    (live1 : ∀ a, ∃ b, q1 e a b) (live2 : ∀ c, ∃ d, q2 e c d) :
    ∃ e, ∀ a, ∃ b, ∀ c, ∃ d, Pass legal q1 q2 e a b c d := by
  refine ⟨e,?_⟩
  intro a
  obtain ⟨b,hb⟩ := live1 a
  refine ⟨b,?_⟩
  intro c
  obtain ⟨d,hd⟩ := live2 c
  exact ⟨d,he,hb,hd⟩

theorem bounded_strategy_defeats (legal : E → Prop) (q1 : E → A → B → Prop)
    (q2 : E → C → D → Prop) (w1 : E → A) (w2 : E → B → C)
    (h : ∀ e b d, ¬ Pass legal q1 q2 e (w1 e) b (w2 e b) d) :
    ¬ (∃ e, ∀ a, ∃ b, ∀ c, ∃ d, Pass legal q1 q2 e a b c d) := by
  rintro ⟨e,he⟩
  obtain ⟨b,hb⟩ := he (w1 e)
  obtain ⟨d,hd⟩ := hb (w2 e b)
  exact h e b d hd

#print axioms mismatch_of_no_pass
#print axioms reduce_later_query
#print axioms reduction_final
#print axioms genuine_legal_solver_wins
#print axioms bounded_strategy_defeats
end R3065
