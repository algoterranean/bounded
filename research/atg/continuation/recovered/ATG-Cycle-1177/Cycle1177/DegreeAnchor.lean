import Std
set_option autoImplicit false
namespace Cycle1177

inductive Poly where
  | leaf : Bool → Poly
  | node : Poly → Poly → Poly

def zero : Poly → Prop
  | .leaf b => b = false
  | .node a b => zero a ∧ zero b

def bound : Poly → Nat → Prop
  | .leaf _, _ => True
  | .node a b, 0 => bound a 0 ∧ zero b
  | .node a b, d+1 => bound a (d+1) ∧ bound b d

def eval : Poly → List Bool → Bool
  | .leaf b, _ => b
  | .node a _, [] => eval a []
  | .node a b, x::xs => if x then Bool.xor (eval a xs) (eval b xs) else eval a xs

def wt : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 1 else 0) + wt xs

theorem zero_eval (p : Poly) (h : zero p) : ∀ xs, eval p xs = false := by
  induction p with
  | leaf b => intro xs; exact h
  | node a b ha hb =>
    intro xs
    cases xs with
    | nil => exact ha h.1 []
    | cons x xs =>
      cases x <;> simp [eval, ha h.1 xs, hb h.2 xs]

theorem low_weight_determines (p : Poly) :
    ∀ d, bound p d → (∀ xs, wt xs ≤ d → eval p xs = false) → zero p := by
  induction p with
  | leaf b =>
    intro d hd h
    exact h [] (by simp [wt])
  | node a b ha hb =>
    intro d hd h
    cases d with
    | zero =>
      constructor
      · apply ha 0 hd.1
        intro xs hx
        exact h (false::xs) (by simpa [wt] using hx)
      · exact hd.2
    | succ d =>
      have za : zero a := by
        apply ha (d+1) hd.1
        intro xs hx
        exact h (false::xs) (by simpa [wt] using hx)
      constructor
      · exact za
      · apply hb d hd.2
        intro xs hx
        have ht := h (true::xs) (by simp [wt]; omega)
        simpa [eval, zero_eval a za xs] using ht

-- A radius-(d-1) ball around the all-zero or all-one block stays
-- in its respective majority fiber of length 2d-1.
theorem low_ball (d k : Nat) (_hd : 0 < d) (hk : k < d) :
    ¬ d ≤ k := by omega

theorem high_ball (d k : Nat) (_hd : 0 < d) (hk : k < d) :
    d ≤ (2*d-1)-k := by omega

-- F2 constant mask on a degree-determining set cannot be hidden:
-- if subtracting the proposed constant vanishes on the ball, it is zero.
theorem ball_mask_global (p : Poly) (d : Nat) (hb : bound p d)
    (h : ∀ xs, wt xs ≤ d → eval p xs = false) :
    ∀ xs, eval p xs = false :=
  zero_eval p (low_weight_determines p d hb h)

theorem composed_reduction {W U A : Type}
    (validW : W → Prop) (validU : U → Prop) (validA : A → Prop)
    (decode : W → U) (transport : U → A)
    (hd : ∀ w, validW w → validU (decode w))
    (ht : ∀ u, validU u → validA (transport u)) :
    ∀ w, validW w → validA (transport (decode w)) :=
  fun w h => ht (decode w) (hd w h)

#print axioms zero_eval
#print axioms low_weight_determines
#print axioms low_ball
#print axioms high_ball
#print axioms ball_mask_global
#print axioms composed_reduction
end Cycle1177
