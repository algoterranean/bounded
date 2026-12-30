import Std
namespace ATG.SafePortfolio2938

def orbit (h : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => h (orbit h x n)

theorem orbit_mono (h : Nat → Nat) (hm : ∀ x y, x≤y → h x≤h y)
    {x y : Nat} (hxy : x≤y) (r : Nat) : orbit h x r≤orbit h y r := by
  induction r with
  | zero => exact hxy
  | succ r ih => exact hm _ _ ih

theorem orbit_add (h : Nat → Nat) (x a b : Nat) :
    orbit h x (a+b)=orbit h (orbit h x a) b := by
  induction b with
  | zero => simp [orbit]
  | succ b ih => rw [Nat.add_succ,orbit,orbit,ih]

-- One fixed total solver A can dominate the orbit of a suitable
-- candidate's envelope H by a fixed number of H iterations per round.
theorem compare_orbits (A H : Nat → Nat) (j k x y : Nat)
    (hm : ∀ x y, x≤y → H x≤H y)
    (hxy : x≤orbit H y k)
    (hdom : ∀ n, A n≤orbit H n j) (r : Nat) :
    orbit A x r≤orbit H y (k+j*r) := by
  induction r with
  | zero => simpa [orbit] using hxy
  | succ r ih =>
    rw [orbit,Nat.mul_succ,←Nat.add_assoc,orbit_add]
    exact Nat.le_trans (hdom _) (orbit_mono H hm ih j)

-- Finite clock inequality from paid candidate description and time:
-- size overhead (m+3)(x+2)^m lies below a single enlarged degree.
theorem absorb_clock (b m overhead : Nat)
    (hb : 2≤b) (hm : overhead≤2^(m+2)) :
    overhead*b^m≤b^(2*m+2) := by
  have e : 2*m+2=(m+2)+m := by omega
  rw [e,Nat.pow_add]
  have h2 : 2^(m+2)≤b^(m+2) := Nat.pow_le_pow_left hb _
  exact Nat.mul_le_mul_right _ (Nat.le_trans hm h2)

theorem nand_clauses (a b z : Bool) :
    ((a || z) && (b || z) && (!a || !b || !z)) = true ↔ z= !(a && b) := by
  cases a <;> cases b <;> cases z <;> decide

def greedy (test : List Bool→Bool) : Nat → List Bool → List Bool
  | 0,p => p
  | k+1,p => greedy test k (p ++ [!(test (p++[false]))])

theorem greedy_viable (Good : List Bool→Prop) (test : List Bool→Bool)
    (h : ∀ p, test p=true ↔ Good p)
    (branch : ∀ p, Good p → Good (p++[false]) ∨ Good (p++[true]))
    (k : Nat) (p : List Bool) (hp : Good p) :
    Good (greedy test k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ k ih =>
    rw [greedy]
    apply ih
    cases ht : test (p++[false])
    · simp
      rcases branch p hp with h0|h1
      · have hh := (h _).mpr h0; rw [ht] at hh; cases hh
      · exact h1
    · simp
      exact (h _).mp ht

#print axioms orbit_mono
#print axioms orbit_add
#print axioms compare_orbits
#print axioms absorb_clock
#print axioms nand_clauses
#print axioms greedy_viable
end ATG.SafePortfolio2938
