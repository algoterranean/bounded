import Std
theorem lex_promote (pref oldSuffix newSuffix bound : Nat)
    (h : oldSuffix < bound) :
    pref*(2*bound)+oldSuffix <
      pref*(2*bound)+bound+newSuffix := by omega

theorem retained_conflict {F W : Type} (valid : F → W → Prop)
    (signed : F → Prop)
    (tests : W → Prop)
    (stable : ∀ f w, signed f → tests w → ¬valid f w)
    (f : F) (w : W) (hs : signed f) (ht : tests w) :
    ¬valid f w := stable f w hs ht

theorem unique_value {W : Type} (Valid : W → Prop)
    (unique : ∀ u v, Valid u → Valid v → u=v)
    (w₁ w₂ : W) (h₁ : Valid w₁) (h₂ : Valid w₂) :
    w₁=w₂ := unique w₁ w₂ h₁ h₂

#print axioms lex_promote
#print axioms retained_conflict
#print axioms unique_value
