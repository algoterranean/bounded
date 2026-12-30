import Lean
namespace Z2091
def I (b : Bool) : Int := if b then 1 else 0
theorem union_step (a b : Bool) : I (a || b)=I a+I b-I (a && b) := by
  cases a <;> cases b <;> decide
theorem union_zero_iff (a b : Bool) : I (a || b)=0 ↔ a=false ∧ b=false := by
  cases a <;> cases b <;> decide
inductive Tree where
 | nil
 | node (a el er : Bool) (l r : Tree)
def Tree.root : Tree → Bool
 | .nil => false
 | .node a _ _ _ _ => a
def Tree.valid : Tree → Prop
 | .nil => True
 | .node a el er l r =>
    (el=true → a=true ∧ l.root=true) ∧
    (er=true → a=true ∧ r.root=true) ∧ l.valid ∧ r.valid
def Tree.charge : Bool → Tree → Nat
 | _, .nil => 0
 | e, .node a el er l r =>
    (if a && !e then 1 else 0) + l.charge el+r.charge er
def Tree.any : Tree → Prop
 | .nil => False
 | .node a _ _ l r => a=true ∨ l.any ∨ r.any
theorem active_lower (t : Tree) (hv : t.valid) (ha : t.any) : 0 < t.charge false := by
  induction t with
  | nil => contradiction
  | node a el er l r il ir =>
    rcases hv with ⟨hl,hr,hvl,hvr⟩
    cases a
    · have hel : el=false := by cases el <;> simp_all
      have her : er=false := by cases er <;> simp_all
      simp [Tree.any] at ha
      simp [Tree.charge,hel,her]
      rcases ha with ha|ha
      · have := il hvl ha
        omega
      · have := ir hvr ha
        omega
    · simp [Tree.charge]; omega
theorem exact_union_dead (capacity bad good : Nat) (h : capacity=bad+good)
    (hs : bad=capacity) : good=0 := by omega
theorem overlap_descent (a b cap : Nat) (h : a+b<cap+cap) :
    a<cap ∨ b<cap := by omega
theorem source_cover {α : Type} (real covered solved dead : α → Prop)
    (h1 : ∀ x, real x → covered x)
    (h2 : ∀ x, covered x → solved x ∨ dead x)
    (h3 : ∀ x, dead x → ¬ real x)
    (x : α) (hx : real x) : solved x :=
  (h2 x (h1 x hx)).elim id (fun h => False.elim (h3 x h hx))
#print axioms union_step
#print axioms union_zero_iff
#print axioms active_lower
#print axioms exact_union_dead
#print axioms overlap_descent
#print axioms source_cover
end Z2091
