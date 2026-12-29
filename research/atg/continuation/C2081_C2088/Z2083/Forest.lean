import Lean
namespace Z2083
def GoodLeaf (budget bad : Nat) : Prop := bad < budget
theorem choose_child (k a b : Nat) (h : a+b<k+k) :
    a<k ∨ b<k := by omega
theorem count_partition (k a b total : Nat) (hs : total=a+b)
    (h : total<k+k) : a<k ∨ b<k := by omega
theorem singleton_good (bad : Nat) (h : bad<1) : bad=0 := by omega
theorem no_bad_clause {α : Type} (cost : α → Nat) (x : α)
    (bad : Nat) (h : cost x ≤ bad) (z : bad=0) : cost x=0 := by omega
inductive Chart : Nat → Type
 | leaf (bad : Nat) : Chart 0
 | branch {n : Nat} (l r : Chart n) : Chart (n+1)
def Chart.bad : {n : Nat} → Chart n → Nat
 | _, .leaf b => b
 | _, .branch l r => l.bad+r.bad
def Chart.ZeroLeaf : {n : Nat} → Chart n → Prop
 | _, .leaf b => b=0
 | _, .branch l r => l.ZeroLeaf ∨ r.ZeroLeaf
theorem lowMass_zeroLeaf (n : Nat) (t : Chart n)
    (h : t.bad < 2^n) : t.ZeroLeaf := by
  induction t with
  | leaf b =>
    simp [Chart.bad, Chart.ZeroLeaf] at *
    omega
  | @branch n l r il ir =>
    have h' : l.bad+r.bad < 2^n+2^n := by
      simpa [Chart.bad, Nat.pow_succ, Nat.mul_two] using h
    cases choose_child (2^n) l.bad r.bad h' with
    | inl hl => exact Or.inl (il hl)
    | inr hr => exact Or.inr (ir hr)
theorem cover_with_dead {α : Type} (real : α → Prop)
    (cover solved dead : α → Prop)
    (hcover : ∀ x, real x → cover x)
    (hclass : ∀ x, cover x → solved x ∨ dead x)
    (hdead : ∀ x, dead x → ¬ real x)
    {x : α} (hr : real x) : solved x := by
  cases hclass x (hcover x hr) with
  | inl hs => exact hs
  | inr hd => exact False.elim (hdead x hd hr)
#print axioms choose_child
#print axioms count_partition
#print axioms singleton_good
#print axioms no_bad_clause
#print axioms lowMass_zeroLeaf
#print axioms cover_with_dead
end Z2083
namespace Z2083
inductive BTree where
 | nil
 | node (active : Bool) (l r : BTree)
def BTree.roots : (parent : Bool) → BTree → Nat
 | _, .nil => 0
 | p, .node a l r => (if a && !p then 1 else 0)+l.roots a+r.roots a
def BTree.anyActive : BTree → Prop
 | .nil => False
 | .node a l r => a=true ∨ l.anyActive ∨ r.anyActive
theorem forest_nonempty_root (t : BTree) (h : t.anyActive) : 0<t.roots false := by
  induction t with
  | nil => contradiction
  | node a l r il ir =>
    cases a
    · simp [BTree.anyActive] at h
      simp [BTree.roots]
      rcases h with hl|hr
      · have := il hl
        omega
      · have := ir hr
        omega
    · simp [BTree.roots]; omega
#print axioms forest_nonempty_root
end Z2083
