import Std
namespace ROOT1423Ext

theorem mp_gate_identity (a b : Fin 3) :
    1-b = (1-(1-a+a*b))+(1-a)*(1-b) := by
  revert a b
  decide

theorem mp_gate_identity2 (a b : Fin 2) :
    1-b = (1-(1-a+a*b))+(1-a)*(1-b) := by
  revert a b
  decide

-- Restricting one global hidden assignment to nested supports gives coherent
-- child values; no recovery of the full assignment is implied.
theorem restrict_coherence {U V W : Type} (β : U → Bool) (f : V → U) (g : W → V) :
    (fun w => β (f (g w))) = (fun w => (fun v => β (f v)) (g w)) := rfl

theorem sound_extension_transport {X Z : Type} (sat : X → Prop) (expanded : X → Z → Prop)
    (hExt : ∀ x, sat x → ∃ z, expanded x z)
    (noExpanded : ¬ ∃ x z, expanded x z) : ¬ ∃ x, sat x := by
  rintro ⟨x,hx⟩
  obtain ⟨z,hz⟩ := hExt x hx
  exact noExpanded ⟨x,z,hz⟩

#print axioms mp_gate_identity
#print axioms mp_gate_identity2
#print axioms restrict_coherence
#print axioms sound_extension_transport
end ROOT1423Ext
