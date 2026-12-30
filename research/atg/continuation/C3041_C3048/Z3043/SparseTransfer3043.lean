import Std
namespace ATG.SparseTransfer3043

def hintBudget : Nat → Nat
  | 0 => 0
  | n+1 => hintBudget n + (n+1)

theorem hintBudget_sq (n : Nat) : hintBudget n ≤ n*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp [hintBudget, Nat.succ_mul, Nat.mul_succ]
    omega

-- The old oracle has one hidden word and at most m positive hint bits
-- per stage m. No future stage can add a query word of length ≤N.
theorem sparse_count (N h w : Nat) (hh : h ≤ N) (hw : w ≤ hintBudget N) :
    h+w ≤ N + N*N :=
  Nat.add_le_add hh (Nat.le_trans hw (hintBudget_sq N))

abbrev Word := List Bool

def lookup (rows : List Word) (q : Word) : Bool := decide (q ∈ rows)

theorem lookup_exact (rows : List Word) (O : Word → Bool) (cap : Nat)
    (complete : ∀ q, q.length ≤ cap → (q ∈ rows ↔ O q = true))
    (q : Word) (hq : q.length ≤ cap) : lookup rows q = O q := by
  cases ho : O q with
  | false =>
    have hn : q ∉ rows := by
      intro h
      have h' := (complete q hq).mp h
      simp [ho] at h'
    simp [lookup, hn, ho]
  | true =>
    have hy : q ∈ rows := (complete q hq).mpr ho
    simp [lookup, hy, ho]

-- Exact bounded query tree; other oracle channel remains literally unchanged.
inductive QueryTree where
  | done : Word → QueryTree
  | background : Word → QueryTree → QueryTree → QueryTree
  | sparse : Word → QueryTree → QueryTree → QueryTree

def eval (B O : Word → Bool) : QueryTree → Word
  | .done w => w
  | .background q a b => (if B q then eval B O a else eval B O b)
  | .sparse q a b => (if O q then eval B O a else eval B O b)

def paid (cap : Nat) : QueryTree → Prop
  | .done _ => True
  | .background _ a b => paid cap a ∧ paid cap b
  | .sparse q a b => q.length ≤ cap ∧ paid cap a ∧ paid cap b

theorem exact_advice_simulation (B O : Word → Bool) (rows : List Word)
    (cap : Nat) (complete : ∀ q, q.length ≤ cap → (q ∈ rows ↔ O q = true)) :
    ∀ T, paid cap T → eval B (lookup rows) T = eval B O T := by
  intro T
  induction T with
  | done w => intro _; rfl
  | background q a b ia ib =>
    intro h
    cases hq : B q <;> simp [eval,hq,ia h.1,ib h.2]
  | sparse q a b ia ib =>
    intro h
    have hq := lookup_exact rows O cap complete q h.1
    cases ho : O q <;> simp [eval,hq,ho,ia h.2.1,ib h.2.2]

-- Formal transfer direction: once exact compiler and explicit advice
-- size bound are supplied, security of background excludes an attack.
theorem security_transfer {A B : Type} (compile : A → B)
    (SuccessA : A → Prop) (SuccessB : B → Prop)
    (preserve : ∀ a, SuccessA a → SuccessB (compile a))
    (hard : ∀ b, ¬ SuccessB b) : ∀ a, ¬ SuccessA a :=
  fun a ha => hard (compile a) (preserve a ha)

#print axioms hintBudget_sq
#print axioms sparse_count
#print axioms lookup_exact
#print axioms exact_advice_simulation
#print axioms security_transfer
end ATG.SparseTransfer3043
