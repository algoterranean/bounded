import Std
namespace Z2059

theorem affine_image_contains {W L : Type}
    (Val Env : W → Prop) (incl : ∀ w, Val w → Env w)
    (p : W → L) (w : W) (hw : Val w) :
    ∃ v, Env v ∧ p v=p w := ⟨w,incl w hw,rfl⟩

theorem palette_coverage {W L K : Type}
    (Val : W → Prop) (p : W → L) (P : L → Prop)
    (key : W → K) (template : L → K)
    (image : ∀ w, Val w → P (p w))
    (factor : ∀ w, Val w → key w=template (p w))
    (w : W) (h : Val w) :
    ∃ l, P l ∧ key w=template l := ⟨p w,image w h,factor w h⟩

theorem semantic_palette_sign {A B : Type} (Raw : A → Prop) (Quot : B → Prop)
    (equiv : (∃ a, Raw a) ↔ ∃ b, Quot b)
    (sign : Bool) (correct : (sign=true) ↔ ∃ b, Quot b) :
    (sign=true) ↔ ∃ a, Raw a := correct.trans equiv.symm

theorem unvisited_palette_needs_check :
    ∃ Truth Sign : Bool → Bool,
      Truth false=Sign false ∧ Truth true≠Sign true := by
  exact ⟨fun x => x,fun _ => false,rfl,by decide⟩

theorem first_final_cases (First Palette Fresh Pass : Prop)
    (cover : First ∨ Palette ∨ Fresh)
    (h₁ : First → Pass) (h₂ : Palette → Pass) (h₃ : Fresh → Pass) :
    Pass := by
  rcases cover with h | h | h
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h

theorem hard_label_enumeration {W L H : Type}
    (Val Env : W → Prop) (incl : ∀ w, Val w → Env w)
    (label : W → L) (decode : L → H) (Hard : H → Prop)
    (sound : ∀ w, Val w → Hard (decode (label w)))
    (hw : ∃ w, Val w) :
    ∃ l, (∃ w, Env w ∧ label w=l) ∧ Hard (decode l) := by
  obtain ⟨w,h⟩ := hw
  exact ⟨label w,⟨w,incl w h,rfl⟩,sound w h⟩

#print axioms affine_image_contains
#print axioms palette_coverage
#print axioms semantic_palette_sign
#print axioms unvisited_palette_needs_check
#print axioms first_final_cases
#print axioms hard_label_enumeration
end Z2059
