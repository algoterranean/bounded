import Std
namespace D1930

theorem exhaustion_no_witness (val : α → Prop) (roster : List α)
    (allCovered : ∀ x, val x → x ∈ roster)
    (allFailed : ∀ x ∈ roster, ¬val x) : ¬∃ x, val x := by
  intro h
  obtain ⟨x,hx⟩ := h
  exact allFailed x (allCovered x hx) hx

theorem recovery_decides {X A : Type} (positive : X → Prop) (val : X → A → Prop)
    (sound : ∀ x a, val x a → positive x)
    (recover : X → A) (complete : ∀ x, positive x → val x (recover x)) (x : X) :
    val x (recover x) ↔ positive x := ⟨sound x _, complete x⟩

theorem late_compact_upgrade {Z A : Type} (Q : Z → A → Prop) (valid : A → Prop)
    (no : Z → Prop) (first : A) (extract : Z → A)
    (guard : ∀ z, Q z first → no z ∧ valid (extract z))
    (sameSign : ∀ z z', Q z first → Q z' (extract z) → no z → no z')
    (noSafe : ∀ z a, Q z a → no z → ¬ valid a) (z z' : Z) :
    ¬ (Q z first ∧ Q z' (extract z)) := by
  intro h
  have hh := guard z h.1
  exact noSafe z' (extract z) h.2 (sameSign z z' h.1 h.2 hh.1) hh.2

theorem finite_exception_patch {X : Type} (P D : X → Prop) (exception : X → Prop)
    (agree : ∀ x, ¬exception x → (D x ↔ P x)) (x : X) [Decidable (exception x)] :
    (if exception x then P x else D x) ↔ P x := by
  by_cases h : exception x
  · simp [h]
  · simpa [h] using agree x h

#print axioms exhaustion_no_witness
#print axioms recovery_decides
#print axioms late_compact_upgrade
#print axioms finite_exception_patch
end D1930
