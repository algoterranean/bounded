import Std
namespace D1954

theorem witness_transport (V : α → Prop) (P : β → Prop)
    (lift : α → β) (proj : β → α)
    (hl : ∀ w, V w → P (lift w))
    (hp : ∀ z, P z → V (proj z)) :
    (∃ w, V w) ↔ ∃ z, P z := by
  constructor
  · intro ⟨w,h⟩; exact ⟨lift w,hl w h⟩
  · intro ⟨z,h⟩; exact ⟨proj z,hp z h⟩

theorem no_terminal_transport (V : α → Prop) (P : β → Prop)
    (lift : α → β) (hl : ∀ w, V w → P (lift w))
    (w : α) (hno : ¬ P (lift w)) : ¬ V w :=
  fun hw => hno (hl w hw)

theorem source_pullback (r : Nat) (old new : Fin r → Prop)
    (replay : ∀ i, new i → old i)
    (wins : ∃ i, ¬ old i) : ∃ i, ¬ new i := by
  rcases wins with ⟨i,hi⟩
  exact ⟨i,fun hn => hi (replay i hn)⟩

theorem disjoint_gadget (bad : α → Prop) (extra : β → Prop)
    (h : ∃ y, ¬extra y) : (∃ x, ¬bad x) ↔ ∃ z : α × β, ¬bad z.1 ∧ ¬extra z.2 := by
  rcases h with ⟨y,hy⟩
  constructor
  · intro ⟨x,hx⟩; exact ⟨(x,y),hx,hy⟩
  · intro ⟨z,hz,_⟩; exact ⟨z.1,hz⟩

#print axioms witness_transport
#print axioms no_terminal_transport
#print axioms source_pullback
#print axioms disjoint_gadget
end D1954
