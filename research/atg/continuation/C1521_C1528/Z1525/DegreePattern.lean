import Std
namespace Z1525

inductive Expr where
  | var (i : Nat)
  | truth
  | falsity
  | conj (a b : Expr)
  | disj (a b : Expr)

def eval (σ : Nat → Bool) : Expr → Bool
  | .var i => σ i
  | .truth => true
  | .falsity => false
  | .conj a b => eval σ a && eval σ b
  | .disj a b => eval σ a || eval σ b

def Hold (W : Nat → Prop) : Expr → Prop
  | .var i => W i
  | .truth => True
  | .falsity => False
  | .conj a b => Hold W a ∧ Hold W b
  | .disj a b => Hold W a ∨ Hold W b

def occurs (i : Nat) : Expr → Prop
  | .var j => i=j
  | .truth | .falsity => False
  | .conj a b | .disj a b => occurs i a ∨ occurs i b

theorem holdsIff (σ : Nat → Bool) (W : Nat → Prop)
    (h : ∀ i, W i ↔ σ i = true) (f : Expr) :
    Hold W f ↔ eval σ f = true := by
  induction f with
  | var i => exact h i
  | truth => simp [Hold, eval]
  | falsity => simp [Hold, eval]
  | conj a b ia ib => simp [Hold, eval, ia, ib, Bool.and_eq_true]
  | disj a b ia ib => simp [Hold, eval, ia, ib, Bool.or_eq_true]

theorem evalAgree (f : Expr) (σ τ : Nat → Bool)
    (h : ∀ i, occurs i f → σ i=τ i) : eval σ f=eval τ f := by
  induction f with
  | var j => exact h j rfl
  | truth => rfl
  | falsity => rfl
  | conj a b ia ib =>
      simp [eval, ia (fun i hi => h i (Or.inl hi)), ib (fun i hi => h i (Or.inr hi))]
  | disj a b ia ib =>
      simp [eval, ia (fun i hi => h i (Or.inl hi)), ib (fun i hi => h i (Or.inr hi))]

def zeros : Nat → Bool := fun _ => false
def only (j : Nat) : Nat → Bool := fun i => decide (i=j)

theorem freshSplit (f : Expr) (j : Nat) (hf : eval zeros f=false)
    (hj : ¬ occurs j f) :
    eval (only j) f=false ∧ eval (only j) (.disj f (.var j))=true := by
  have he : eval (only j) f=eval zeros f := by
    apply evalAgree
    intro i hi
    have hne : i≠j := by
      intro h
      subst i
      exact hj hi
    simp [only, zeros, hne]
  constructor
  · rw [he, hf]
  · simp [eval, he, hf, only]

theorem freshSplitMissing (f : Expr) (j : Nat) (hf : eval zeros f=false) :
    eval zeros (.disj f (.var j))=false := by
  simp [eval, zeros, hf]

theorem counterAssignmentBlocks (σ : Nat → Bool) (W : Nat → Prop)
    (h : ∀ i, W i ↔ σ i=true) (f g : Expr)
    (hg : eval σ g=true) (hf : eval σ f=false) :
    ¬(Hold W g → Hold W f) := by
  intro transport
  have hG : Hold W g := (holdsIff σ W h g).mpr hg
  have hF : eval σ f=true := (holdsIff σ W h f).mp (transport hG)
  simp [hf] at hF

#print axioms holdsIff
#print axioms evalAgree
#print axioms freshSplit
#print axioms freshSplitMissing
#print axioms counterAssignmentBlocks
end Z1525
