import Std
namespace Z2003

theorem local_consequence {A P : Type} (Cell Val : A → Prop)
    (proj : A → P) (Allowed Eqn : P → Prop)
    (actual : ∀ a, Cell a → Val a → Allowed (proj a))
    (sound : ∀ p, Allowed p → Eqn p)
    (a : A) (hc : Cell a) (hv : Val a) : Eqn (proj a) :=
  sound _ (actual a hc hv)

theorem dead_profile {A P : Type} (Cell Val : A → Prop)
    (proj : A → P) (Allowed : P → Prop)
    (actual : ∀ a, Cell a → Val a → Allowed (proj a))
    (none : ∀ p, ¬ Allowed p) (a : A) :
    ¬ (Cell a ∧ Val a) := by
  rintro ⟨hc,hv⟩
  exact none _ (actual a hc hv)

theorem complete_branch {A : Type} (Cell Val : A → Prop) (b : A → Bool)
    (left : ∀ a, Cell a → b a=false → ¬ Val a)
    (right : ∀ a, Cell a → b a=true → ¬ Val a) :
    ∀ a, Cell a → ¬ Val a := by
  intro a h
  cases hb : b a with
  | false => exact left a h hb
  | true => exact right a h hb

theorem xor_addition_step (a b c x m n : Bool)
    (h : (a ^^ b) = c) :
    ((a ^^ (m && x)) ^^ (b ^^ (n && x))) =
      (c ^^ (((m ^^ n)) && x)) := by
  subst c
  cases a <;> cases b <;> cases x <;> cases m <;> cases n <;> decide

theorem merged_exclusion {A P Q : Type} (Val : A → Prop)
    (p : A → P) (q : P → Q) (D : P → Prop)
    (sound : ∀ a, Val a → D (p a)) (bad : Q)
    (excluded : ∀ x, D x → q x ≠ bad)
    (a : A) (h : Val a) : q (p a) ≠ bad := excluded _ (sound _ h)

theorem splice {A : Type} (F G : A → Prop)
    (transport : ∀ a, F a → G a) (neg : ∀ a, ¬ G a) :
    ∀ a, ¬ F a := by
  intro a h
  exact neg _ (transport _ h)

theorem verified_size_retrieval {A B : Type} (Accepted : A → B → Prop)
    (Decode : A → B) (a : A) (h : Accepted a (Decode a)) :
    ∃ p, Accepted a p := ⟨Decode a,h⟩

#print axioms local_consequence
#print axioms dead_profile
#print axioms complete_branch
#print axioms xor_addition_step
#print axioms merged_exclusion
#print axioms splice
#print axioms verified_size_retrieval
end Z2003
