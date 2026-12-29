import Std
namespace A1740
variable {F W X CT C : Type}
def safe (Val : F → W → Prop) (Acc : F → C → Prop) :=
  ∀ F₀ w c, Acc F₀ c → Val F₀ w → False

theorem omitted_secret_safety
    (Val : F → W → Prop) (Acc : F → C → Prop)
    (Open : F → C → X → Prop) (Inv : X → Prop)
    (Dec : F → W → C → X)
    (hSound : ∀ f c, Acc f c → ∃ x, Open f c x)
    (hBinding : ∀ f c x w, Open f c x → Val f w → Inv (Dec f w c))
    (hOmit : ∀ x, ¬ Inv x) :
    safe Val Acc := by
  intro f w c ha hv
  obtain ⟨x,hx⟩ := hSound f c ha
  exact hOmit _ (hBinding f c x w hx hv)

def enc' (valid : F → X → Bool) (enc : F → X → CT)
    (f : F) (m : X) : Sum X CT :=
  if valid f m then Sum.inl m else Sum.inr (enc f m)

theorem false_statement_same (valid : F → X → Bool) (enc : F → X → CT)
    (f : F) (h : ∀ m, valid f m = false) :
    ∀ m, enc' valid enc f m = Sum.inr (enc f m) := by
  intro m
  simp [enc',h]

theorem witness_payload_leaks (valid : F → X → Bool) (enc : F → X → CT)
    (f : F) (m : X) (h : valid f m = true) :
    enc' valid enc f m = Sum.inl m := by
  simp [enc',h]

theorem special_bad_excluded (special correct extracted basebad : Bool)
    (h₁ : special = true → extracted = true)
    (h₂ : special = false → correct = true → extracted = false → basebad = true) :
    correct = true → extracted = false → basebad = true := by
  intro hc he
  cases hs : special
  · exact h₂ hs hc he
  · have h := h₁ hs
    rw [he] at h
    contradiction

end A1740
