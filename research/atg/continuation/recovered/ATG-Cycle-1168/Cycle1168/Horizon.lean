import Std
set_option autoImplicit false
namespace Cycle1168

-- Once challenge length is bounded polynomially in the candidate length,
-- a fixed-round learner has a fixed length exponent.
def grow (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * (grow d k)

theorem grow_eq_pow (d k : Nat) : grow d k = d^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [grow,ih,Nat.pow_succ,Nat.mul_comm]

theorem grow_bound (m d k z : Nat) (h : z ≤ m^(grow d k)) :
    z^d ≤ m^(grow d (k+1)) := by
  rw [grow, Nat.mul_comm d, Nat.pow_mul]
  exact Nat.pow_le_pow_left h d

-- A single low-horizon perfect code precludes every bounded refuter at once.
def Perfect (failure : Nat → Nat → Prop) (e b : Nat) : Prop :=
  ∀ f, f ≤ b → ¬ failure e f

theorem no_bounded_refuter (failure : Nat → Nat → Prop)
    (e b : Nat) (h : Perfect failure e b) :
    ¬ ∃ f, f ≤ b ∧ failure e f := by
  rintro ⟨f,hf,hbad⟩
  exact h f hf hbad

theorem perfect_smaller (failure : Nat → Nat → Prop) (e a b : Nat)
    (h : Perfect failure e b) (hab : a ≤ b) :
    Perfect failure e a := by
  intro f hf
  exact h f (Nat.le_trans hf hab)

-- Upper rate conversion: m^(s*j) <= n^s when m^j <= n.
theorem rate_bound (m s j n r : Nat) (hm : 1 ≤ m)
    (hn : m^j ≤ n) (hr : r ≤ j*s) : m^r ≤ n^s := by
  calc
    m^r ≤ m^(j*s) := Nat.pow_le_pow_right hm hr
    _ = (m^j)^s := Nat.pow_mul m j s
    _ ≤ n^s := Nat.pow_le_pow_left hn s

-- Fixed-round game: a maximal transcript has no legal extension.
def HasExtension (legal : List Nat → Prop) (v : List Nat) : Prop :=
  ∃ x, legal (v ++ [x])

theorem maximal_no_extension (legal : List Nat → Prop)
    (v : List Nat) (h : ∀ w, legal w → w.length ≤ v.length) :
    ¬ HasExtension legal v := by
  rintro ⟨x,hx⟩
  have hh := h (v ++ [x]) hx
  simp at hh
  omega

-- Bounded terminal witness functions: a length bound contradicts a
-- perfect prefix, independently of the witness algorithm's running time.
theorem selector_impossible (failure : Nat → Nat → Prop)
    (e b : Nat) (h : Perfect failure e b)
    (select : Nat → Nat) (hl : select e ≤ b) :
    ¬ failure e (select e) := h (select e) hl

#print axioms grow_eq_pow
#print axioms grow_bound
#print axioms no_bounded_refuter
#print axioms perfect_smaller
#print axioms rate_bound
#print axioms maximal_no_extension
#print axioms selector_impossible
end Cycle1168
