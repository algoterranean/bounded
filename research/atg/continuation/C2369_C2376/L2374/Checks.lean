import Std
namespace L2374
theorem true_axiom_eliminate (Z W : Type) (A : Z → Prop) (R : W → Prop)
    (allTrue : ∀ z, A z) (w : W) (z : Z) (h : ¬ A z ∨ R w) : R w := by
  exact h.resolve_left (fun hn => hn (allTrue z))
theorem witness_projection (Z W : Type) (A : Z → Prop) (R : W → Prop)
    (allTrue : ∀ z, A z) (h : ∃ z w, ¬ A z ∨ R w) : ∃ w, R w := by
  obtain ⟨z,w,hw⟩ := h
  exact ⟨w,true_axiom_eliminate Z W A R allTrue w z hw⟩
theorem apply_reduction (X Y Z W : Type) (Q : Y → Z → Prop) (R : X → W → Prop)
    (f : X → Y) (g : X → Z → W) (totalQ : ∀ y, ∃ z, Q y z)
    (correct : ∀ x z, Q (f x) z → R x (g x z)) : ∀ x, ∃ w, R x w := by
  intro x
  obtain ⟨z,hz⟩ := totalQ (f x)
  exact ⟨g x z,correct x z hz⟩
theorem compose_projection {A B C : Type} (f : A→B) (g : B→C)
    (P : A→Prop) (Q : B→Prop) (R : C→Prop)
    (h : ∀ x, P x → Q (f x)) (k : ∀ y, Q y → R (g y)) :
    ∀ x, P x → R (g (f x)) := fun x hx => k (f x) (h x hx)
theorem guard_sound (p q : Prop) (h : p ∧ q) : p := h.1
theorem false_branch_absent (p q : Prop) (hp : p) (h : ¬p ∨ q) : q :=
  h.resolve_left (fun e => e hp)
#print axioms true_axiom_eliminate
#print axioms witness_projection
#print axioms apply_reduction
#print axioms compose_projection
#print axioms guard_sound
#print axioms false_branch_absent
end L2374
