import Std
namespace ATG.PaperII.Split1657
/-- Existential hidden prefix on a disjoint lane can be eliminated
semantically after freezing the common key. -/
theorem disjoint_refute {H W : Type} (P : H → Prop) (V : W → Prop)
    (joint : ∀ h w, ¬(P h ∧ V w)) (prefixExists : ∃ h,P h) :
    ∀ w, ¬V w := by
  obtain ⟨h,hh⟩ := prefixExists
  intro w hw
  exact joint h w ⟨hh,hw⟩

/-- One listed separator value need support an actual prefix; no hidden
prefix assignment is output by the certificate decoder. -/
theorem separator_refute {H W I : Type} (P : H → Prop) (V : W → Prop)
    (coord : H → I) (advice : I)
    (joint : ∀ h w, coord h = advice → ¬(P h ∧ V w))
    (actual : ∃ h, P h ∧ coord h = advice) :
    ∀ w, ¬V w := by
  obtain ⟨h,hp,hc⟩ := actual
  intro w hw
  exact joint h w hc ⟨hp,hw⟩

theorem crossing_gate_true (w : Bool) : (true && w)=w := rfl

theorem crossing_gate_false (w : Bool) : (false && w)=false := rfl

#print axioms disjoint_refute
#print axioms separator_refute
#print axioms crossing_gate_true
#print axioms crossing_gate_false
end ATG.PaperII.Split1657
