import Std
namespace Z1806
def cost : List Nat → Nat
  | [] => 0
  | x :: xs => x+1 + cost xs
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + triangle n
theorem index_cost_from (xs : List Nat) (base : Nat)
    (h : ∀ i : Nat, ∀ v, xs[i]? = some v → base+i ≤ v) :
    triangle xs.length + base*xs.length ≤ cost xs := by
  induction xs generalizing base with
  | nil => simp [triangle,cost]
  | cons x xs ih =>
    have hx : base ≤ x := by
      simpa using h 0 x rfl
    have ht : ∀ i : Nat, ∀ v, xs[i]? = some v → (base+1)+i ≤ v := by
      intro i v hi
      have hh := h (i+1) v (by simpa using hi)
      omega
    have hp := ih (base+1) ht
    simp only [List.length_cons, triangle, cost, Nat.mul_add, Nat.add_mul] at *
    omega

theorem index_cost (xs : List Nat) (h : ∀ i : Nat, ∀ v, xs[i]? = some v → i ≤ v) :
    triangle xs.length ≤ cost xs := by
  simpa using index_cost_from xs 0 (by simpa using h)

theorem triangle_twice (n : Nat) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle, Nat.mul_add, Nat.add_mul, ih]
    omega

theorem active_preserved {V : Type} (orig out : V → Bool) (clauses : List (List (V × Bool)))
    (sel : List (V × Bool))
    (choose : ∀ c ∈ clauses, ∃ l ∈ c, l ∈ sel)
    (hmatches : ∀ l ∈ sel, out l.1 = l.2) :
    ∀ c ∈ clauses, ∃ l ∈ c, out l.1 = l.2 := by
  intro c hc
  obtain ⟨l,hl,hs⟩ := choose c hc
  exact ⟨l,hl,hmatches l hs⟩

theorem support_capacity (d N : Nat) (hcost : 3*triangle d ≤ N) :
    3*d*(d+1) ≤ 2*N := by
  have h := triangle_twice d
  rw [Nat.mul_assoc, ← h]
  have hh := Nat.mul_le_mul_left 2 hcost
  simpa [Nat.mul_left_comm] using hh

#print axioms index_cost
#print axioms triangle_twice
#print axioms active_preserved
#print axioms support_capacity
end Z1806
