import Std
namespace Boundary3028

/-- Product of locally retained label sets cannot be covered by
    cylinder forbiddances unless one local set is completely forbidden. -/
theorem forbidden_cylinder {I : Type} {L : I→Type}
    (F : ∀ i, L i→Prop)
    (h : ∀ a : (∀ i,L i), ∃ i,F i (a i)) :
    ∃ i, ∀ l : L i,F i l := by
  classical
  by_cases he : ∃ i, ∀ l : L i,F i l
  · exact he
  · have hn : ∀ i, ∃ l : L i, ¬F i l := by
      intro i
      by_cases hx : ∃ l : L i, ¬F i l
      · exact hx
      · exfalso
        apply he
        refine ⟨i,?_⟩
        intro l
        by_cases hl : F i l
        · exact hl
        · exact False.elim (hx ⟨l,hl⟩)
    let a : ∀ i,L i := fun i=>Classical.choose (hn i)
    obtain ⟨i,hi⟩ := h a
    exact False.elim ((Classical.choose_spec (hn i)) hi)

/-- Certified local label forbiddance implies the full prefix is empty
    when its complete label alphabet is forbidden. -/
theorem all_labels_empty {I : Type} {L W : I→Type}
    (F : ∀ i,L i→Prop) (Valid : ∀ i,W i→Prop)
    (label : ∀ i,W i→L i)
    (sound : ∀ i w,Valid i w→¬F i (label i w))
    (covers : ∀ a : (∀ i,L i),∃ i,F i (a i)) :
    ∃ i,∀ w : W i,¬Valid i w := by
  obtain ⟨i,hi⟩ := forbidden_cylinder F covers
  exact ⟨i,fun w hw=>(sound i w hw) (hi (label i w))⟩

/-- A concrete finite label choice is incompatible with a proved
    forbidden coordinate, independent of every other branch value. -/
theorem label_conflict {I : Type} {L W : I→Type}
    {F : ∀ i,L i→Prop} {Valid : ∀ i,W i→Prop}
    {label : ∀ i,W i→L i}
    (sound : ∀ i w,Valid i w→¬F i (label i w))
    {a : ∀ i,L i}{i : I}(hi:F i (a i)) {w:W i}
    (hw:Valid i w) : label i w≠a i := by
  intro he
  exact (sound i w hw) (he.symm ▸ hi
  )

#print axioms forbidden_cylinder
#print axioms all_labels_empty
#print axioms label_conflict
end Boundary3028
