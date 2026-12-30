import Std
namespace Z1979
theorem split_value (a b : Bool) :
    (a && b) = if a then b else false := by cases a <;> rfl

theorem equal_affine_product (a b : Bool) (h : a=b) : (a && b)=a := by
  subst b
  cases a <;> rfl

theorem opposite_affine_product (a b : Bool) (h : a = !b) :
    (a && b)=false := by
  subst a
  cases b <;> rfl

theorem projected_surj {A B C : Type} (f : A → B) (p : B → C)
    (hf : ∀ b, ∃ a, f a=b) (hp : ∀ c, ∃ b, p b=c) :
    ∀ c, ∃ a, p (f a)=c := by
  intro c
  obtain ⟨b,hb⟩ := hp c
  obtain ⟨a,ha⟩ := hf b
  exact ⟨a,ha ▸ hb⟩

theorem half_count (a b N : Nat) (h : a+b < 2*N) :
    min a b < N := by
  rw [Nat.two_mul] at h
  apply Nat.lt_of_not_ge
  intro hn
  have ha := Nat.le_trans hn (Nat.min_le_left a b)
  have hb := Nat.le_trans hn (Nat.min_le_right a b)
  exact (Nat.not_lt_of_ge (Nat.add_le_add ha hb)) h

theorem prefix_step (a b t : Nat) (h : a+b < 2^(t+1)) :
    min a b < 2^t := by
  rw [Nat.pow_succ, Nat.mul_comm] at h
  exact half_count a b (2^t) h

theorem no_root_of_zero {A B : Type} (f : A → B) (C : B → Nat)
    (sound : ∀ a, 0 < C (f a)) (y : B) (h : C y=0) :
    ¬ ∃ a, f a=y := by
  rintro ⟨a,ha⟩
  have h1 := sound a
  rw [ha,h] at h1
  exact (Nat.lt_irrefl 0) h1

theorem checked_root_lift {A B : Type} (eval : A → B) (Val : B → Prop)
    (a : A) (w : B) (h : eval a=w) (hw : Val w) :
    Val (eval a) := h ▸ hw

#print axioms split_value
#print axioms equal_affine_product
#print axioms opposite_affine_product
#print axioms projected_surj
#print axioms half_count
#print axioms prefix_step
#print axioms no_root_of_zero
#print axioms checked_root_lift
end Z1979
