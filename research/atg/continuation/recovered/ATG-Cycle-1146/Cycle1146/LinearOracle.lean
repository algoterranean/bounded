import Std
namespace Cycle1146

inductive Vec : Nat → Type
  | nil : Vec 0
  | cons {n : Nat} : Bool → Vec n → Vec (n+1)

def add : {n : Nat} → Vec n → Vec n → Vec n
  | _, .nil, .nil => .nil
  | _, .cons b v, .cons c w => .cons (b ^^ c) (add v w)

def dot : {n : Nat} → Vec n → Vec n → Bool
  | _, .nil, .nil => false
  | _, .cons b v, .cons c w => (b && c) ^^ dot v w

theorem dot_add {n : Nat} (r a b : Vec n) :
    dot r (add a b) = (dot r a ^^ dot r b) := by
  induction r with
  | nil => cases a; cases b; rfl
  | cons x r ih =>
    cases a with
    | cons y a =>
      cases b with
      | cons z b =>
        simp only [add, dot, ih]
        cases x <;> cases y <;> cases z <;> cases dot r a <;> cases dot r b <;> decide

theorem add_involution {n : Nat} (a b : Vec n) : add (add a b) b = a := by
  induction a with
  | nil => cases b; rfl
  | cons x a ih =>
    cases b with
    | cons y b =>
      simp only [add, ih]
      cases x <;> cases y <;> rfl

theorem kernel_shift_preserves {n : Nat} (rows : List (Vec n)) (table shift : Vec n)
    (h : ∀ r ∈ rows, dot r shift = false) :
    ∀ r ∈ rows, dot r (add table shift) = dot r table := by
  intro r hr
  rw [dot_add, h r hr]
  cases dot r table <;> rfl

theorem kernel_shift_flips {n : Nat} (r table shift : Vec n)
    (h : dot r shift = true) :
    dot r (add table shift) = !(dot r table) := by
  rw [dot_add, h]
  cases dot r table <;> rfl

/-- The affine-fiber pairing is a fixed-point-free involution when the
hidden coordinate is changed and all previously observed rows vanish. -/
theorem affine_fiber_pairing {n : Nat} (rows : List (Vec n)) (r table shift : Vec n)
    (hz : ∀ u ∈ rows, dot u shift = false) (ho : dot r shift = true) :
    (∀ u ∈ rows, dot u (add table shift) = dot u table) ∧
    dot r (add table shift) = !(dot r table) ∧
    add (add table shift) shift = table ∧ add table shift ≠ table := by
  refine ⟨kernel_shift_preserves rows table shift hz, kernel_shift_flips r table shift ho,
    add_involution table shift, ?_⟩
  intro he
  have hh := kernel_shift_flips r table shift ho
  rw [he] at hh
  cases hval : dot r table <;> simp [hval] at hh

/-- Conditional probability numerator/denominator arithmetic at the
reserved-rank cutoff, expressed without rational arithmetic. -/
theorem hit_budget (K d Q : Nat) (hd : 8*d ≤ K) (hq : 8*(Q+1) ≤ K) :
    2*(d+Q+1) ≤ K-d := by omega

theorem exposed_rank_budget (j R Q K : Nat) (hj : j ≤ R) (hR : 8*(R*(Q+1)) ≤ K) :
    8*(j*(Q+1)) ≤ K := by
  exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (Q+1) hj)) hR

#print axioms dot_add
#print axioms add_involution
#print axioms kernel_shift_preserves
#print axioms kernel_shift_flips
#print axioms affine_fiber_pairing
#print axioms hit_budget
#print axioms exposed_rank_budget
end Cycle1146
