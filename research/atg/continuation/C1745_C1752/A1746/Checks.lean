import Std
namespace A1746
variable {F W C Z : Type}

theorem intrinsic_safe (Acc : F → C → Prop) (Val : F → W → Prop)
    (J : Z → Prop) (recover : F → C → W → Z)
    (h : ∀ f c w, Acc f c → Val f w → J (recover f c w))
    (hOmit : ∀ z, ¬ J z) :
    ∀ f c w, Acc f c → Val f w → False := by
  intro f c w hc hw
  exact hOmit _ (h f c w hc hw)

theorem bounded_family_safe (Acc : F → C → Prop) (Val : F → W → Prop)
    (J : Nat → Z → Prop) (recover : F → C → W → Z)
    (h : ∀ f c w, Acc f c → Val f w → ∃ r, J r (recover f c w))
    (hOmit : ∀ r z, ¬ J r z) :
    ∀ f c w, Acc f c → Val f w → False := by
  intro f c w hc hw
  obtain ⟨r, hr⟩ := h f c w hc hw
  exact hOmit r _ hr

-- A retained digest, signature and preimage constitute the compressed
-- anchor even when the opening is unavailable.
theorem erased_nonce_not_enough (digest sig preimage nonce : Bool)
    (hd : digest = true) (hs : sig = true) (hp : preimage = true)
    (hn : nonce = false) :
    (digest && sig && preimage) = true ∧
      (digest && sig && preimage && nonce) = false := by
  simp [hd,hs,hp,hn]

-- Integer numerator form of two equal-probability distinguishing arms:
-- correct = real-success + fake-failure.  If the real success exceeds
-- fake success, correct exceeds the half-baseline.
theorem advantage_num (den real fake : Nat)
    (hf : fake ≤ den) (h : fake < real) :
    den < real + (den - fake) := by omega

end A1746
