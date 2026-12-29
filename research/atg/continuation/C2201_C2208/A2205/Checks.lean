import Std
namespace A2205
theorem postprocess_domination (a b c k : Nat) (h : a ≤ k*b) :
 a*c ≤ k*(b*c) := by
 simpa [Nat.mul_assoc] using Nat.mul_le_mul_right c h
theorem positive_sampling_reflects {F W : Type} (ambient model : F → W → Prop)
 (embed : ∀ f w, model f w → ambient f w)
 (saturated : ∀ f, (∃ w, ambient f w) → ∃ w, model f w)
 (f : F) : (∃ w, model f w) ↔ ∃ w, ambient f w := by
 constructor
 · intro h
   obtain ⟨w,hw⟩ := h
   exact ⟨w,embed f w hw⟩
 · exact saturated f
theorem relative_receipt_safe {F W C A : Type} (Val : F → W → Prop)
 (Anchor : A → Prop) (Receipt : F → C → Prop) (d : F → C → W → A)
 (transport : ∀ f c w, Receipt f c → Val f w → Anchor (d f c w))
 (omitted : ∀ a, ¬ Anchor a) (f : F) (c : C) (hc : Receipt f c) :
 ∀ w, ¬ Val f w := by
 intro w hw
 exact omitted _ (transport f c w hc hw)
theorem witnessed_or_receipt_complete {F W C : Type} (Val : F → W → Prop)
 (Accept : F → C → Prop)
 (safe : ∀ f c, Accept f c → ∀ w, ¬ Val f w)
 (coverage : ∀ f, (∃ w, Val f w) ∨ ∃ c, Accept f c)
 (f : F) : (¬ ∃ w, Val f w) ↔ ∃ c, Accept f c := by
 constructor
 · intro hn
   rcases coverage f with h | h
   · exact False.elim (hn h)
   · exact h
 · intro h hp
   obtain ⟨c,hc⟩ := h
   obtain ⟨w,hw⟩ := hp
   exact safe f c hc w hw
theorem wrapper_positive_transfer {F W : Type} (J : F → F) (Val : F → W → Prop)
 (lift : W → W) (h : ∀ f w, Val f w → Val (J f) (lift w))
 (f : F) (w : W) (hw : Val f w) : ∃ v, Val (J f) v :=
 ⟨lift w,h f w hw⟩
#print axioms postprocess_domination
#print axioms positive_sampling_reflects
#print axioms relative_receipt_safe
#print axioms witnessed_or_receipt_complete
#print axioms wrapper_positive_transfer
end A2205
