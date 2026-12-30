import Std
set_option autoImplicit false
namespace Cycle1179

inductive Tree where
  | leaf : Nat → Tree
  | join : Tree → Tree → Tree

def leaves : Tree → Nat
  | .leaf _ => 1
  | .join a b => leaves a + leaves b

def nodes : Tree → Nat
  | .leaf _ => 1
  | .join a b => 1 + nodes a + nodes b

-- Surrogate for an actual operator with additive output-length budget.
def length (C : Nat) : Tree → Nat
  | .leaf l => l
  | .join a b => C + length C a + length C b

def cappedLeaves (M : Nat) : Tree → Prop
  | .leaf l => l ≤ M
  | .join a b => cappedLeaves M a ∧ cappedLeaves M b

theorem additive_tree (C M : Nat) (t : Tree)
    (h : cappedLeaves M t) :
    length C t ≤ M * leaves t + C * nodes t := by
  induction t with
  | leaf l => simp [length, leaves, nodes, cappedLeaves] at *; omega
  | join a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    simp only [length, leaves, nodes, Nat.mul_add]
    omega

-- Rigid grammar choices: one rule for each nonterminal globally,
-- not a separate choice for each occurrence.
theorem n_le_pow_two (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < 2^n := Nat.pow_pos (by decide)
    omega

def prod : List Nat → Nat
  | [] => 1
  | x::xs => x * prod xs

theorem choice_count (xs : List Nat) : prod xs ≤ 2^xs.sum := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp only [prod, List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul (n_le_pow_two x) ih

-- Additive RHS templates: at most M data occurrences in each rule.
theorem layer_budget (M B k x : Nat)
    (hx : x ≤ B*(M+1)^k) :
    (M+1)*x ≤ B*(M+1)^(k+1) := by
  rw [Nat.pow_succ]
  calc
    (M+1)*x ≤ (M+1)*(B*(M+1)^k) := Nat.mul_le_mul_left _ hx
    _ = B*((M+1)^k*(M+1)) := by ac_rfl

-- Abstract quantified-cut composition: the earlier universal-existential
-- lemma is reusable twice, rather than spelling out its witness term.
def Grow (B : Nat → Nat) (q : Nat) : Prop :=
  ∀ x, 0 < x → ∃ y, 0 < y ∧ B x + q ≤ B y

theorem grow_double (B : Nat → Nat) (q : Nat)
    (h : Grow B q) : Grow B (2*q) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  obtain ⟨z,hz,hyz⟩ := h y hy
  exact ⟨z,hz,by omega⟩

theorem succinct_growth (B : Nat → Nat) (base : Grow B 1) :
    ∀ k, Grow B (2^k) := by
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact grow_double B (2^k) ih

theorem huge_witness (B len : Nat → Nat) (k y : Nat)
    (h : 2^k ≤ B y) (hl : 2^(B y) ≤ len y) :
    2^(2^k) ≤ len y :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) h) hl

#print axioms additive_tree
#print axioms n_le_pow_two
#print axioms choice_count
#print axioms layer_budget
#print axioms grow_double
#print axioms succinct_growth
#print axioms huge_witness
end Cycle1179
