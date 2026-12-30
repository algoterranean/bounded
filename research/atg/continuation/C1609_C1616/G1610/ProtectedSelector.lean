import Lean
namespace G1610

theorem selector_eq {W V : Type} (G : W → Prop) (H : V → Prop)
    (s : W → Bool) (t : V → Bool) (A C : Prop)
    (incompat : A → C → False)
    (g0 : ∀ w, G w → s w = false → A)
    (g1 : ∀ w, G w → s w = true → C)
    (h0 : ∀ v, H v → t v = false → A)
    (h1 : ∀ v, H v → t v = true → C)
    (w : W) (v : V) (hw : G w) (hv : H v) : s w = t v := by
  cases hs : s w <;> cases ht : t v
  · rfl
  · exact False.elim (incompat (g0 w hw hs) (h1 v hv ht))
  · exact False.elim (incompat (h0 v hv ht) (g1 w hw hs))
  · rfl

theorem saturated_nonconstant_refutes {W Y : Type} (G : W → Prop)
    (s : W → Bool) (obs : W → Y) (f : Y → Bool)
    (identity : ∀ w, G w → s w = f (obs w))
    (constant : ∀ w v, G w → G v → s w = s v)
    (lift : W → Y → W)
    (valid : ∀ w y, G w → G (lift w y))
    (realizes : ∀ w y, G w → obs (lift w y) = y)
    (a b : Y) (hne : f a ≠ f b) : ∀ w, ¬ G w := by
  intro w hw
  have ha := valid w a hw
  have hb := valid w b hw
  apply hne
  calc
    f a = s (lift w a) := by rw [identity _ ha, realizes _ _ hw]
    _ = s (lift w b) := constant _ _ ha hb
    _ = f b := by rw [identity _ hb, realizes _ _ hw]

theorem canonical_selector {W Y : Type} (G : W → Prop)
    (s : W → Bool) (obs : W → Y) (f : Y → Bool)
    (identity : ∀ w, G w → s w = f (obs w))
    (constant : ∀ w v, G w → G v → s w = s v)
    (sect : W → W) (rep : Y → Y)
    (valid : ∀ w, G w → G (sect w))
    (realizes : ∀ w, G w → obs (sect w) = rep (obs w))
    (w : W) (hw : G w) : s w = f (rep (obs w)) := by
  calc
    s w = s (sect w) := constant _ _ hw (valid w hw)
    _ = f (rep (obs w)) := by rw [identity _ (valid w hw), realizes _ hw]

theorem branch_A_iff (A C : Prop) (inc : A → C → False) :
    ((A ∨ C) → A) ↔ ¬ C := by
  constructor
  · intro h c
    exact inc (h (Or.inr c)) c
  · intro h ac
    rcases ac with a | c
    · exact a
    · exact False.elim (h c)

theorem branch_C_iff (A C : Prop) (inc : A → C → False) :
    ((A ∨ C) → C) ↔ ¬ A := by
  constructor
  · intro h a
    exact inc a (h (Or.inl a))
  · intro h ac
    rcases ac with a | c
    · exact False.elim (h a)
    · exact c

#print axioms selector_eq
#print axioms saturated_nonconstant_refutes
#print axioms canonical_selector
#print axioms branch_A_iff
#print axioms branch_C_iff
end G1610
