import Std
namespace ROOT1719

theorem fixed_bound_complete {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop) (B : F → C → Prop)
    (cover : ∀ f, (∃ w, Val f w) ∨ ∃ c, Accept f c ∧ B f c)
    (safe : ∀ f w c, Val f w → Accept f c → False)
    (f : F) : (¬ ∃ w, Val f w) ↔ ∃ c, Accept f c ∧ B f c := by
  constructor
  · intro hn
    rcases cover f with h | h
    · exact False.elim (hn h)
    · exact h
  · rintro ⟨c,hc,_⟩ ⟨w,hw⟩
    exact safe f w c hw hc

theorem stronger_cap {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop)
    (B B' : F → C → Prop)
    (incl : ∀ f c, B f c → B' f c)
    (cover : ∀ f, (∃ w, Val f w) ∨ ∃ c, Accept f c ∧ B f c)
    (safe : ∀ f w c, Val f w → Accept f c → False)
    (f : F) : (¬ ∃ w, Val f w) ↔ ∃ c, Accept f c ∧ B' f c := by
  apply fixed_bound_complete Val Accept B' _ safe f
  intro x
  rcases cover x with hx | ⟨c,hc,hb⟩
  · exact Or.inl hx
  · exact Or.inr ⟨c,hc,incl x c hb⟩

theorem decider_gives_verifier {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop) (B : F → C → Prop)
    (d : F → Bool) (w : F → W) (c : F → C)
    (positive : ∀ f, d f = true → Val f (w f))
    (negative : ∀ f, d f = false → Accept f (c f) ∧ B f (c f))
    (safe : ∀ f w c, Val f w → Accept f c → False)
    (f : F) : (¬ ∃ w, Val f w) ↔ ∃ c, Accept f c ∧ B f c := by
  apply fixed_bound_complete Val Accept B _ safe f
  intro x
  cases hd : d x with
  | false => exact Or.inr ⟨c x, negative x hd⟩
  | true => exact Or.inl ⟨w x, positive x hd⟩

theorem independence_iff_false_of_proof_calibration
    (truth prove posNeg : Prop)
    (cal : prove ↔ truth) (noNeg : ¬ posNeg) :
    (¬ prove ∧ ¬ posNeg) ↔ ¬ truth := by
  constructor
  · intro h ht
    exact h.1 (cal.mpr ht)
  · intro ht
    exact ⟨fun hp => ht (cal.mp hp), noNeg⟩

#print axioms fixed_bound_complete
#print axioms stronger_cap
#print axioms decider_gives_verifier
#print axioms independence_iff_false_of_proof_calibration
end ROOT1719

namespace ROOT1719

-- Acceptance existence reflects without a bound when the verifier is
-- sound on every accepted record. A new cap parameter is irrelevant here.
theorem old_verifier_reflect {F W₁ W₂ C₁ C₂ : Type}
    (Val₁ : F → W₁ → Prop) (Val₂ : F → W₂ → Prop)
    (A₁ : F → C₁ → Prop) (A₂ : F → C₂ → Prop)
    (sat_agrees : ∀ f, (∃ w, Val₁ f w) ↔ ∃ w, Val₂ f w)
    (acc_agrees : ∀ f, (∃ c, A₁ f c) ↔ ∃ c, A₂ f c)
    (complete₂ : ∀ f, (¬ ∃ w, Val₂ f w) → ∃ c, A₂ f c)
    (safe₂ : ∀ f w c, Val₂ f w → A₂ f c → False)
    (f : F) : (¬ ∃ w, Val₁ f w) ↔ ∃ c, A₁ f c := by
  constructor
  · intro hn
    apply (acc_agrees f).mpr
    apply complete₂ f
    intro hs
    exact hn ((sat_agrees f).mpr hs)
  · intro ha hs
    obtain ⟨c,hc⟩ := (acc_agrees f).mp ha
    obtain ⟨w,hw⟩ := (sat_agrees f).mp hs
    exact safe₂ f w c hw hc

#print axioms old_verifier_reflect
end ROOT1719
