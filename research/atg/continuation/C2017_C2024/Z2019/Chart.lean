import Std
namespace Z2019

theorem actual_descent {W : Type} (Val : Nat → W → Prop) (Leaf : Nat → Prop) [DecidablePred Leaf]
    (cover : ∀ i w, Val i w → ¬ Leaf i → ∃ j u, j<i ∧ Val j u) :
    ∀ i w, Val i w → ∃ j u, Leaf j ∧ Val j u := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro w hw
    by_cases h : Leaf i
    · exact ⟨i,w,h,hw⟩
    · obtain ⟨j,u,hj,hu⟩ := cover i w hw h
      exact ih j hj u hu

inductive Path (Edge : Nat → Nat → Prop) : Nat → Nat → Prop
  | nil (i : Nat) : Path Edge i i
  | step {i j k : Nat} : Edge i j → Path Edge j k → Path Edge i k

theorem path_lift {W : Type} (Val : Nat → W → Prop) (Edge : Nat → Nat → Prop)
    (sectionMap : ∀ i j, Edge i j → ∀ w, Val j w → ∃ u, Val i u)
    {i j : Nat} (p : Path Edge i j) (w : W) (h : Val j w) :
    ∃ u, Val i u := by
  induction p with
  | nil i => exact ⟨w,h⟩
  | step he hp ih =>
    obtain ⟨v,hv⟩ := ih h
    exact sectionMap _ _ he v hv

theorem canonical_leaf_transport {A B : Type} (F : A → Prop) (Core : B → Prop)
    (project : A → B) (lift : B → A)
    (forward : ∀ x, F x → Core (project x))
    (back : ∀ z, Core z → F (lift z)) :
    (∃ x, F x) ↔ (∃ z, Core z) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨project x,forward x h⟩
  · rintro ⟨z,h⟩
    exact ⟨lift z,back z h⟩

theorem forward_not_reverse :
    (False → True) ∧ ¬ (True → False) := by
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact h True.intro

theorem isolated_leaf {W L : Type} (Val : L → W → Prop)
    (unique : ∀ l x y, Val l x → Val l y → x=y)
    (l : L) (w : W) (h : Val l w) :
    ∀ v, Val l v ↔ v=w := by
  intro v
  constructor
  · intro hv
    exact unique l v w hv h
  · intro hv
    subst v
    exact h

theorem verified_local_recovery {W : Type} (F : W → Prop) (Val : W → Prop)
    (lift : W → W) (sound : ∀ w, Val w → F (lift w))
    (w : W) (h : Val w) : ∃ x, F x := ⟨lift w,sound w h⟩

#print axioms actual_descent
#print axioms path_lift
#print axioms canonical_leaf_transport
#print axioms forward_not_reverse
#print axioms isolated_leaf
#print axioms verified_local_recovery
end Z2019
