import Std
namespace L1739
theorem lower_failure_descent (Bad : Nat → Prop)
    (step : ∀ r, Bad r → ∃ s, s<r ∧ Bad s) (r : Nat) : ¬ Bad r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro b
    obtain ⟨s,hs,hb⟩ := step r b
    exact ih s hs hb
theorem authorized_sound {F W J : Type} (Val : F→W→Prop)
    (Target : J→Prop) (f : F)
    (transport : W→J) (correct : ∀ w,Val f w→Target (transport w))
    (omission : ¬∃ t,Target t) : ¬∃ w,Val f w := by
  rintro ⟨w,hw⟩
  exact omission ⟨transport w,correct w hw⟩
theorem provenance_safety {F C : Type} (Sig : F→C→Prop)
    (Positive : F→Prop) (Auth : Nat→F→Prop)
    (prov : ∀ f c,Sig f c→∃ r,Auth r f)
    (sound : ∀ r f,Auth r f→¬Positive f) :
    ∀ f c,Sig f c→¬Positive f := by
  intro f c h
  obtain ⟨r,hr⟩ := prov f c h
  exact sound r f hr
theorem positive_signature_forces_type {F C : Type} (Sig : F→C→Prop)
    (Positive : F→Prop) (Auth : Nat→F→Prop)
    (sound : ∀ r f,Auth r f→¬Positive f) (f : F) (c : C)
    (s : Sig f c) (p : Positive f) :
    Sig f c ∧ ∀ r,¬Auth r f :=
  ⟨s,fun r a=>sound r f a p⟩
#print axioms lower_failure_descent
#print axioms authorized_sound
#print axioms provenance_safety
#print axioms positive_signature_forces_type
end L1739
