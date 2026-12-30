import Std
set_option autoImplicit false
namespace Cycle1182

def iter (G : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | j+1 => G (iter G b j)

theorem step_increases (G : Nat → Nat) (inc : ∀ n, n ≤ G n)
    (b j : Nat) : iter G b j ≤ iter G b (j+1) := inc _

theorem profile_closure {F W : Type} (V : F → W → Prop)
    (cF : F → Nat) (cW : W → Nat) (G : Nat → Nat)
    (profile : ∀ f B, cF f ≤ B → (∃ w, V f w) →
        ∃ w, V f w ∧ cW w ≤ G B)
    (f : F) (b j : Nat) (hf : cF f ≤ iter G b j)
    (sat : ∃ w, V f w) :
    ∃ w, V f w ∧ cW w ≤ iter G b (j+1) :=
  profile f (iter G b j) hf sat

theorem iter_add (G : Nat → Nat) (b j k : Nat) :
    iter G b (j+k) = iter G (iter G b j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G (iter G b (j+k)) = G (iter G (iter G b j) k)
    rw [ih]

theorem iter_double (G : Nat → Nat) (growth : ∀ x, 2*x ≤ G x)
    (b j k : Nat) : 2^k * iter G b j ≤ iter G b (j+k) := by
  rw [iter_add]
  generalize iter G b j = a
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc]
    have hh := Nat.mul_le_mul_left 2 ih
    -- use multiplication normal forms explicitly below
    simp only [iter]
    calc
      2^k * a * 2 ≤ 2 * iter G a k := by
        rw [Nat.mul_comm]
        exact hh
      _ ≤ G (iter G a k) := growth _

theorem fits_degree (b n t : Nat) (h : t ≤ 2^(2^b)) :
    t ≤ (n+2)^(2^b) :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) (2^b))

-- Bounded induction transfer via a reflected least counterexample.
theorem least_bad_induction (P : Nat → Prop) (a : Nat)
    (base : P 0)
    (step : ∀ x, x < a → P x → P (x+1))
    (leastBad : ¬ P a → ∃ y, y ≤ a ∧ ¬ P y ∧ ∀ z, z < y → P z) :
    P a := by
  by_cases ha : P a
  · exact ha
  · obtain ⟨y,hy,hbad,hmin⟩ := leastBad ha
    cases y with
    | zero => exact False.elim (hbad base)
    | succ y =>
      have hprev := hmin y (by omega)
      exact False.elim (hbad (step y (by omega) hprev))

#print axioms step_increases
#print axioms profile_closure
#print axioms iter_add
#print axioms iter_double
#print axioms fits_degree
#print axioms least_bad_induction
end Cycle1182
