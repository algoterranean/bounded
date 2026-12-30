import Std
namespace ROOT1399

theorem successful_history_cannot_all_pass (r : Nat)
    (Q : Fin r → Prop)
    (winning : ∃ i, ¬Q i) : ¬∀ i, Q i := by
  intro h
  obtain ⟨i, hi⟩ := winning
  exact hi (h i)

theorem prior_yes_excludes_fresh_negative {F W : Type}
    (Val : F → W → Prop) (Fj Fi : F) (w : W)
    (oldValid : Val Fj w) (newNegative : ∀ a, ¬Val Fi a) : Fj ≠ Fi := by
  intro h
  subst Fj
  exact newNegative w oldValid

theorem prior_no_same_key_not_yes {F : Type} (Yes : F → Prop)
    (Fj Fi : F) (oldNo : ¬Yes Fj) (newYes : Yes Fi) : Fj ≠ Fi := by
  intro h
  subst Fj
  exact oldNo newYes

theorem guard_parameter_substitution {P A F W Y V H : Type}
    (Val : F → W → Prop) (Inv : Y → V → Prop)
    (Yf : P → Y) (B : P → F → H → Prop)
    (transport : P → F → H → W → V)
    (sound : ∀ p f h w, B p f h → Val f w → Inv (Yf p) (transport p f h w))
    (param : P → A → H) (next : P → A → F)
    (p : P) (a : A) (w : W)
    (b : B p (next p a) (param p a))
    (v : Val (next p a) w) :
    Inv (Yf p) (transport p (next p a) (param p a) w) :=
  sound p (next p a) (param p a) w b v

#print axioms successful_history_cannot_all_pass
#print axioms prior_yes_excludes_fresh_negative
#print axioms prior_no_same_key_not_yes
#print axioms guard_parameter_substitution
end ROOT1399
