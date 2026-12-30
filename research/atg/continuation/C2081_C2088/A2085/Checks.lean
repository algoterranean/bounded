import Std
namespace A2085
theorem and_deviation (x y a b : Bool) :
 Bool.xor (Bool.and x y) (Bool.and a b) =
 Bool.xor (Bool.and (Bool.xor x a) y) (Bool.and a (Bool.xor y b)) := by
 cases x <;> cases y <;> cases a <;> cases b <;> decide
theorem indicator_partition (x : Bool) : Bool.xor (!x) x = true := by
 cases x <;> decide
theorem indicator_annihilate (x a : Bool) :
 Bool.and (Bool.xor (Bool.xor x a) true) (Bool.xor x a) = false := by
 cases x <;> cases a <;> decide
theorem exact_projected_classifier {V X : Type}
 (E R : V → Prop) (P : V → X) (Image Good : X → Prop)
 (sound : ∀ v, E v → Image (P v))
 (lift : ∀ x, Image x → ∃ v, E v ∧ P v = x)
 (factor : ∀ v, E v → (R v ↔ Good (P v))) :
 (∃ v, E v ∧ R v) ↔ ∃ x, Image x ∧ Good x := by
  constructor
  · intro h
    obtain ⟨v,he,hr⟩ := h
    exact ⟨P v,sound v he,(factor v he).mp hr⟩
  · intro h
    obtain ⟨x,hi,hg⟩ := h
    obtain ⟨v,he,hp⟩ := lift x hi
    refine ⟨v,he,(factor v he).mpr ?_⟩
    simpa [hp] using hg
theorem transported_negative {V X W : Type}
 (Carrier : V → Prop) (Image : X → Prop) (P : V → X)
 (decode : X → W) (Valid : W → Prop)
 (cover : ∀ v, Carrier v → Image (P v))
 (transport : ∀ v, Carrier v → Valid (decode (P v)))
 (empty : ∀ x, Image x → ¬ Valid (decode x)) :
 ¬ ∃ v, Carrier v := by
  intro h
  obtain ⟨v,hv⟩ := h
  exact empty (P v) (cover v hv) (transport v hv)
theorem invalid_menu_only_no_return {V X W : Type}
 (Carrier : V → Prop) (Image : X → Prop) (P : V → X)
 (decode : X → W) (Valid : W → Prop)
 (cover : ∀ v, Carrier v → Image (P v))
 (empty : ∀ x, Image x → ¬ Valid (decode x)) :
 ¬ ∃ v, Carrier v ∧ Valid (decode (P v)) := by
  intro h
  obtain ⟨v,hv,hw⟩ := h
  exact empty (P v) (cover v hv) hw
#print axioms and_deviation
#print axioms indicator_partition
#print axioms indicator_annihilate
#print axioms exact_projected_classifier
#print axioms transported_negative
#print axioms invalid_menu_only_no_return
end A2085
