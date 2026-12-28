import Std
namespace G1403

theorem same_class_pick_replays {Key Class Prefix : Type}
    (κ : Key → Class) (D : Class → Prefix) (next : Prefix → Key) (f : Key)
    (matchClass : κ (next (D (κ f))) = κ f) :
    D (κ (next (D (κ f)))) = D (κ f) := by rw [matchClass]

theorem same_class_polarity_replays {Key Class Prefix : Type}
    (κ : Key → Class) (D : Class → Prefix) (next : Prefix → Key)
    (polarity : Prefix → Bool) (f : Key)
    (matchClass : κ (next (D (κ f))) = κ f) :
    polarity (D (κ (next (D (κ f))))) = polarity (D (κ f)) := by
  rw [matchClass]

theorem decoded_key_pass_impossible {Key Class Prefix : Type}
    (κ : Key → Class) (D : Class → Prefix) (next : Prefix → Key)
    (Good : Prefix → Prop) (Pass : Key → Prefix → Prop)
    (winning : ∀ p, Good p → ¬ Pass (next p) p)
    (actualGuard : ∀ f, Good (D (κ f)) → Pass f (D (κ f)))
    (f : Key) (matchClass : κ (next (D (κ f))) = κ f) :
    ¬ Good (D (κ f)) := by
  intro hp
  have replay := same_class_pick_replays κ D next f matchClass
  have h := actualGuard (next (D (κ f))) (by rw [replay]; exact hp)
  rw [replay] at h
  exact winning (D (κ f)) hp h

theorem projected_class_preserved {Old New Class Key : Type}
    (κ : Key → Class) (nextOld : Old → Key) (nextNew : New → Key)
    (project : New → Old) (p : New)
    (sameKey : nextOld (project p) = nextNew p) :
    κ (nextOld (project p)) = κ (nextNew p) := by rw [sameKey]

#print axioms same_class_pick_replays
#print axioms same_class_polarity_replays
#print axioms decoded_key_pass_impossible
#print axioms projected_class_preserved
end G1403
