import Std
namespace L1707
-- Fixed certificate and universal soundness protect the same old key.
theorem old_negative {W C : Type} (V : W → Prop) (Cert : C → Prop)
    (c : C) (hc : Cert c) (sound : ∀ w d, V w → Cert d → False) :
    ¬ ∃ w, V w := by
  rintro ⟨w,hw⟩
  exact sound w c hw hc
theorem retained_positive {W : Type} (Old New : W → Prop)
    (h : ∃ w, Old w) (keep : ∀ w, Old w → New w) : ∃ w, New w := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,keep w hw⟩
theorem fixed_induction_witness {I W C : Type} (V : I → W → Prop) (Cert : I → C → Prop)
    (prev : I → I) (i : I) (v : W) (c : C)
    (pos : V (prev i) v) (neg : Cert i c)
    (sound : ∀ j w d, V j w → Cert j d → False) :
    (∃ w, V (prev i) w) ∧ ¬(∃ w, V i w) := by
  exact ⟨⟨v,pos⟩,fun ⟨w,hw⟩ => sound i w c hw neg⟩
-- A stronger theory's new total witness contradicts existential-reflection.
theorem missing_total_obstruction {X W : Type} (Old New : X → W → Prop)
    (x : X) (miss : ¬∃ w,Old x w)
    (reflect : (∃ w,New x w) → ∃ w,Old x w)
    (total : ∀ z,∃ w,New z w) : False :=
  miss (reflect (total x))
#print axioms old_negative
#print axioms retained_positive
#print axioms fixed_induction_witness
#print axioms missing_total_obstruction
end L1707
