import OrdinaryTransfer2673

/-! Ordinary exact nonnegative-integer shared arithmetic circuits, with
arbitrary constants, normalized wire-for-wire to the original candidate
binary circuit. This last bridge is external ordinary semantics, not a
new literal object proof with arbitrary large numeric values. -/

open FeasibleLowerBounds
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Oliveira
namespace R2673
noncomputable section
open Classical

inductive AWire (n s : ℕ) where
  | scalar (c : ℕ)
  | edge (i j : Fin n) (h : i ≠ j)
  | gate (i : Fin s)

inductive ANet (n : ℕ) : ℕ → Type where
  | empty : ANet n 0
  | push {s} (c : ANet n s) (op : Op) (x y : AWire n s) : ANet n (s+1)

structure ACircuit (n s : ℕ) where
  net : ANet n s
  out : AWire n s

variable {n s : ℕ}

def AWire.normalize : AWire n s → FeasibleLowerBounds.Wire n s
  | .scalar c => if c = 0 then .zero else .one
  | .edge i j h => .edge i j h
  | .gate i => .gate i

def ANet.normalize : {s : ℕ} → ANet n s → FeasibleLowerBounds.Net n s
  | _,.empty => .empty
  | _,.push c op x y => .push c.normalize op x.normalize y.normalize

def ACircuit.normalize (C : ACircuit n s) : FeasibleLowerBounds.Circuit n s :=
  ⟨C.net.normalize,C.out.normalize⟩

def AWire.val (g : FeasibleLowerBounds.Graph) (v : Fin s → ℕ) : AWire n s → ℕ
  | .scalar c => c
  | .edge i j _ => if g i j then 1 else 0
  | .gate i => v i

def addMul (op : Op) (x y : ℕ) := match op with
  | .join => x+y
  | .meet => x*y

def ANet.vals (g : FeasibleLowerBounds.Graph) : {s : ℕ} → ANet n s → Fin s → ℕ
  | _,.empty => Fin.elim0
  | _,.push c op x y =>
    let v := c.vals g
    Fin.cons (addMul op (x.val g v) (y.val g v)) v

def ACircuit.val (C : ACircuit n s) (g : FeasibleLowerBounds.Graph) :=
  C.out.val g (C.net.vals g)

theorem wire_support (g : FeasibleLowerBounds.Graph) (v : Fin s → ℕ) (b : Fin s → Prop)
    (h : ∀ i, v i ≠ 0 ↔ b i) (w : AWire n s) :
    w.val g v ≠ 0 ↔ w.normalize.value g b := by
  cases w with
  | scalar c => by_cases hc : c = 0 <;> simp [AWire.val,AWire.normalize,hc,FeasibleLowerBounds.Wire.value]
  | edge i j hne => by_cases hg : g i j <;> simp [AWire.val,AWire.normalize,hg,FeasibleLowerBounds.Wire.value]
  | gate i => exact h i

theorem op_support (op : Op) (x y : ℕ) (a b : Prop)
    (hx : x ≠ 0 ↔ a) (hy : y ≠ 0 ↔ b) :
    addMul op x y ≠ 0 ↔ op.eval a b := by
  rw [←hx,←hy]
  cases op <;> by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;>
    simp [addMul,Op.eval,h1,h2,Nat.add_eq_zero,Nat.mul_eq_zero]

theorem net_support (g : FeasibleLowerBounds.Graph) (c : ANet n s) (i : Fin s) :
    c.vals g i ≠ 0 ↔ c.normalize.values g i := by
  induction c with
  | empty => exact i.elim0
  | @push s c op x y ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [ANet.vals,ANet.normalize,FeasibleLowerBounds.Net.values,Fin.cons_zero]
      apply op_support
      · exact wire_support g _ _ ih x
      · exact wire_support g _ _ ih y
    | succ i =>
      simp only [ANet.vals,ANet.normalize,FeasibleLowerBounds.Net.values,Fin.cons_succ]
      exact ih i

theorem circuit_support (C : ACircuit n s) (g : FeasibleLowerBounds.Graph) :
    C.val g ≠ 0 ↔ C.normalize.value g :=
  wire_support g _ _ (net_support g C.net) C.out

/-- No gate blowup; arbitrary nonnegative input constants are normalized by
support. The literal object Bound is for the uniform normalized clipped
arithmetic graph-board sentence, whose ordinary exact arithmetic counterpart
follows by this wire-for-wire semantic equivalence. -/
theorem numeric_clique (ℓ : ℕ) : ∃ N, Bound (sentence ℓ (max 2 ℓ+1) N) ∧
    ∀ n ≥ N, ∀ s, ∀ C : ACircuit n s,
      (∀ g, Ordinary.Simple n g → (C.val g ≠ 0 ↔ FeasibleLowerBounds.Clique n (max 2 ℓ+1) g)) →
      n^ℓ < s := by
  obtain ⟨N,h,hN⟩ := arithmetic_clique ℓ
  refine ⟨N,h,?_⟩
  intro n hn s C hgood
  apply hN n hn s C.normalize 1 (by decide)
  intro g hg
  exact (ordinary_support C.normalize 1 (by decide) hg).trans ((circuit_support C g).symm.trans (hgood g hg))

#print axioms wire_support
#print axioms op_support
#print axioms net_support
#print axioms circuit_support
#print axioms numeric_clique
end
end R2673
