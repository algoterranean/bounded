import Std
namespace A2061
def desired (oldVal oldSign newSign : Bool) : Bool :=
 if oldVal = oldSign then newSign else !newSign
theorem desired_truth (a b c : Bool) : desired a b c = c ↔ a = b := by
 cases a <;> cases b <;> cases c <;> decide
theorem clause_preserve {L M : Type} (old : L → Prop) (new : M → Prop)
 (f : L → M) (align : ∀ l, old l → new (f l))
 (C : List L) (h : ∃ l, l ∈ C ∧ old l) :
 ∃ m, m ∈ C.map f ∧ new m := by
  obtain ⟨l,hl,ht⟩ := h
  exact ⟨f l,List.mem_map.mpr ⟨l,hl,rfl⟩,align l ht⟩
theorem residual_sound {V : Type} (fixed : V → Option Bool) (x : V → Bool)
 (C : List (V × Bool)) (agree : ∀ v b, fixed v = some b → x v = b)
 (h : (∃ l, l ∈ C ∧ fixed l.1 = some l.2) ∨
      (∃ l, l ∈ C ∧ fixed l.1 = none ∧ x l.1 = l.2)) :
 ∃ l, l ∈ C ∧ x l.1 = l.2 := by
  cases h with
  | inl h =>
    obtain ⟨l,hl,hf⟩ := h
    exact ⟨l,hl,agree l.1 l.2 hf⟩
  | inr h =>
    obtain ⟨l,hl,_,hx⟩ := h
    exact ⟨l,hl,hx⟩
theorem release_complete {V : Type} (fixed : V → Option Bool) (x : V → Bool)
 (released : V → Prop)
 (cover : ∀ v b, fixed v = some b → x v ≠ b → released v) :
 ∀ v b, fixed v = some b → ¬released v → x v = b := by
  intro v b hf hn
  by_cases h : x v = b
  · exact h
  · exact False.elim (hn (cover v b hf h))
theorem ancestry_transport {F A B : Type} (norm : F → F)
 (ValA : F → A → Prop) (ValB : F → B → Prop)
 (lift : F → A → B)
 (forward : ∀ f a, ValA f a → ValB (norm f) (lift f a))
 (old cur : F) (w : A) (heq : norm old = cur) (valid : ValA old w) :
 ValB cur (lift old w) := by
  rw [← heq]
  exact forward old w valid
#print axioms desired_truth
#print axioms clause_preserve
#print axioms residual_sound
#print axioms release_complete
#print axioms ancestry_transport
end A2061
