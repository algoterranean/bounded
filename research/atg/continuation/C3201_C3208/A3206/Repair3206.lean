import Std
namespace A3206
variable {α : Type} [DecidableEq α]

def repair (small sat : α → Bool) (p l r x : α) : Bool :=
  if small x then sat x else
  if x = p then (small l && sat l) || (small r && sat r) else false

theorem small_preserved (small sat : α → Bool) (p l r x : α)
    (hx : small x = true) :
    repair small sat p l r x = sat x := by simp [repair,hx]

theorem large_child (small sat : α → Bool) (p l r x : α)
    (hx : small x = false) (hne : x ≠ p) :
    repair small sat p l r x = false := by simp [repair,hx,hne]

theorem repair_split (small sat : α → Bool) (p l r : α)
    (hl : l ≠ p) (hr : r ≠ p)
    (down : small p = true → small l = true ∧ small r = true)
    (split : sat p = (sat l || sat r)) :
    repair small sat p l r p =
      (repair small sat p l r l || repair small sat p l r r) := by
  cases hp : small p
  · cases h₁ : small l <;> cases h₂ : small r <;>
      simp [repair,hp,h₁,h₂,hl,hr]
  · have h := down hp
    simp [repair,hp,h.1,h.2,split]

theorem impossible_selected_split (small sat run : α → Bool) (p l r : α)
    (hl : l ≠ p) (hr : r ≠ p)
    (down : small p = true → small l = true ∧ small r = true)
    (split : sat p = (sat l || sat r))
    (hp : run p = repair small sat p l r p)
    (h₁ : run l = repair small sat p l r l)
    (h₂ : run r = repair small sat p l r r) :
    ¬ (run p ≠ (run l || run r)) := by
  rw [hp,h₁,h₂,repair_split small sat p l r hl hr down split]
  simp

theorem impossible_selected_leaf (run sat : α → Bool) (x : α)
    (correct : run x = sat x) : ¬ run x ≠ sat x := by simp [correct]

/-- Fixed round count iterating a polynomial degree depending on k. -/
theorem pow_chain (s : Nat → Nat) (B a : Nat)
    (init : s 0 ≤ B) (step : ∀ i, s (i+1) ≤ s i ^ a) :
    ∀ i, s i ≤ B ^ (a ^ i) := by
  intro i
  induction i with
  | zero => simpa using init
  | succ i ih =>
    calc
      s (i+1) ≤ s i ^ a := step i
      _ ≤ (B ^ (a^i)) ^ a := Nat.pow_le_pow_left ih a
      _ = B ^ (a^(i+1)) := by rw [←Nat.pow_mul,Nat.pow_succ]

#print axioms small_preserved
#print axioms large_child
#print axioms repair_split
#print axioms impossible_selected_split
#print axioms impossible_selected_leaf
#print axioms pow_chain
end A3206
