import Std
namespace A1909

theorem olderFromEmbargo (issue register current : Nat)
    (forbidden : ¬ register ≤ issue) (earlier : register < current) : issue < current := by omega

theorem memoRigid {α : Type} (record : Nat → α) (a b : Nat) (same : a = b) : record a = record b := by rw [same]

theorem canonicalLift {α β : Type} (lift : α → β) (d d' : α) (w w' : β)
    (a : w = lift d) (b : w' = lift d') (same : d = d') : w = w' := by rw [a,b,same]

theorem orderedConflict {α : Type} (lt : α → α → Prop) (w u : α)
    (order : lt w u ∨ lt u w) : (∃ z, z = w ∧ lt z u) ∨ (∃ z, z = u ∧ lt z w) := by
  rcases order with h | h
  · exact Or.inl ⟨w,rfl,h⟩
  · exact Or.inr ⟨u,rfl,h⟩

theorem directExtensionDebt {α β : Type} (r : α → Prop) (g : β → Prop)
    (hr : ∃ x, r x) : (∃ z, g z) ↔ (∃ x z, r x ∧ g z) := by
  constructor
  · rintro ⟨z,hz⟩; obtain ⟨x,hx⟩ := hr; exact ⟨x,z,hx,hz⟩
  · rintro ⟨_,z,_,hz⟩; exact ⟨z,hz⟩
#print axioms olderFromEmbargo
#print axioms canonicalLift
#print axioms directExtensionDebt
end A1909
