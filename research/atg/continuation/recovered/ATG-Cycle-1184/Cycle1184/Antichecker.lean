import Std
set_option autoImplicit false
namespace Cycle1184

-- Any certified reduction to a search task with a genuine selector
-- gives a genuine selector, independently of the proof certificate.
theorem selector_composes {X Y U V : Type}
    (Q : X → U → Prop) (R : Y → V → Prop)
    (c : X → Y) (d : X → V → U) (r : Y → V)
    (reduce : ∀ x v, R (c x) v → Q x (d x v))
    (correct : ∀ y, R y (r y)) :
    ∀ x, Q x (d x (r (c x))) := fun x => reduce x _ (correct (c x))

-- If a reduction's image already admits a certified local selector,
-- its target certificate is dispensable.
theorem restricted_selector {X Y U V : Type}
    (Q : X → U → Prop) (R : Y → V → Prop)
    (c : X → Y) (d : X → V → U) (a : X → V)
    (reduce : ∀ x v, R (c x) v → Q x (d x v))
    (localCorrect : ∀ x, R (c x) (a x)) :
    ∀ x, Q x (d x (a x)) := fun x => reduce x _ (localCorrect x)

-- A dictionary correct on every listed challenge cannot be refuted by that list.
theorem dictionary_no_test {E F : Type} (ok : E → F → Prop)
    (L : List F) (e : E) (correct : ∀ f ∈ L, ok e f) :
    ¬ ∃ f ∈ L, ¬ ok e f := by
  intro h
  obtain ⟨f,hf,hn⟩ := h
  exact hn (correct f hf)

-- Count bound for each code's accepted tuples, assuming at most half
-- of the possible challenges are successful.
theorem half_pow (a b t : Nat) (h : 2*a ≤ b) :
    2^t * a^t ≤ b^t := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left h t

-- At most 2^m codes, t independent samples: union budget divided by 2^λ.
theorem union_budget (m lam a b : Nat) (h : 2*a ≤ b) :
    2^lam * (2^m * a^(m+lam)) ≤ b^(m+lam) := by
  have hh := half_pow a b (m+lam) h
  rw [Nat.pow_add] at hh
  calc
    2^lam * (2^m * a^(m+lam)) = 2^m * 2^lam * a^(m+lam) := by ac_rfl
    _ ≤ b^(m+lam) := hh

theorem list_length_floor (m t L overhead : Nat)
    (h : m < overhead * (t * (L+1)+1)) :
    m / (overhead*(L+1)+1) ≤ t + overhead := by
  apply Nat.div_le_of_le_mul
  have hh : m < overhead * t * (L+1)+overhead := by
    simpa [Nat.mul_add, Nat.mul_assoc] using h
  calc
    m ≤ overhead * t * (L+1)+overhead := Nat.le_of_lt hh
    _ = t*(overhead*(L+1))+overhead := by
      rw [Nat.mul_comm overhead t, Nat.mul_assoc]
    _ ≤ (t+overhead)*(overhead*(L+1)+1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    _ = (overhead*(L+1)+1)*(t+overhead) := Nat.mul_comm _ _

#print axioms selector_composes
#print axioms restricted_selector
#print axioms dictionary_no_test
#print axioms half_pow
#print axioms union_budget
#print axioms list_length_floor
end Cycle1184
