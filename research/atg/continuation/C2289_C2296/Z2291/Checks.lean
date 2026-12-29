import Std
namespace Z2291
def allConst (C : List (List Bool)) (b : Bool) : Prop :=
  ∀ c ∈ C, b ∈ c
theorem const_conj (C D : List (List Bool)) (b : Bool) :
  allConst (C++D) b ↔ allConst C b ∧ allConst D b := by
  simp only [allConst, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc=>h c (Or.inl hc),fun c hc=>h c (Or.inr hc)⟩
  · rintro ⟨a,b'⟩ c (h|h)
    · exact a c h
    · exact b' c h
theorem both_sign_taut (C : List (List Bool))
  (h : ∀ c ∈ C, false ∈ c ∧ true ∈ c) (b : Bool) : allConst C b := by
  intro c hc
  cases b
  · exact (h c hc).1
  · exact (h c hc).2
theorem fallback_union {F W : Type} (Val : F→W→Prop)
  (easy : F→Prop) (stored : F→Prop)
  (h : ∀ f, easy f→∃w, Val f w)
  (g : ∀ f, stored f→∃w, Val f w) (f : F)
  (acc : easy f ∨ stored f) : ∃w, Val f w :=
  acc.elim (h f) (g f)
theorem promoted_outside {F W : Type} (Val : F→W→Prop)
  (easy stored : F→Prop) (f : F) (w : W)
  (no : ¬(easy f ∨ stored f)) (_ : Val f w) : ¬ easy f ∧ ¬ stored f :=
  ⟨fun h=>no (Or.inl h),fun h=>no (Or.inr h)⟩
theorem residual_rank (m k : Nat) (h : m < k) : m+1 ≤ k := by omega
theorem append_residual (C D : List (List Bool))
  (h : ∀ b, ¬ allConst C b) (b : Bool) : ¬ allConst (C++D) b :=
  fun g=>h b ((const_conj C D b).mp g).1
#print axioms const_conj
#print axioms both_sign_taut
#print axioms fallback_union
#print axioms promoted_outside
#print axioms residual_rank
#print axioms append_residual
end Z2291
