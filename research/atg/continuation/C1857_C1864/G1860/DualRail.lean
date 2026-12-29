import Std
namespace G1860

inductive Expr where
  | var (i : Nat)
  | const (b : Bool)
  | inv (x : Expr)
  | conj (x y : Expr)
  | disj (x y : Expr)

def eval (t : Nat → Bool) : Expr → Bool
  | .var i => t i
  | .const b => b
  | .inv x => !(eval t x)
  | .conj x y => eval t x && eval t y
  | .disj x y => eval t x || eval t y

def rail (p n : Nat → Bool) : Expr → Bool × Bool
  | .var i => (p i, n i)
  | .const b => (b,!b)
  | .inv x => ((rail p n x).2,(rail p n x).1)
  | .conj x y => ((rail p n x).1 && (rail p n y).1,(rail p n x).2 || (rail p n y).2)
  | .disj x y => ((rail p n x).1 || (rail p n y).1,(rail p n x).2 && (rail p n y).2)

def extendsSigns (p n t : Nat → Bool) : Prop :=
  ∀ i, (p i = true → t i = true) ∧ (n i = true → t i = false)

theorem rail_sound (p n t : Nat → Bool) (h : extendsSigns p n t) (e : Expr) :
    ((rail p n e).1 = true → eval t e = true) ∧
    ((rail p n e).2 = true → eval t e = false) := by
  induction e with
  | var i => exact h i
  | const b => cases b <;> simp [rail,eval]
  | inv x ih =>
    constructor <;> simp only [rail,eval]
    · intro hx; simp [ih.2 hx]
    · intro hx; simp [ih.1 hx]
  | conj x y hx hy =>
    constructor <;> simp only [rail,eval]
    · intro hh
      have hh' := Bool.and_eq_true_iff.mp hh
      simp [hx.1 hh'.1,hy.1 hh'.2]
    · intro hh
      rcases Bool.or_eq_true_iff.mp hh with h|h
      · simp [hx.2 h]
      · simp [hy.2 h]
  | disj x y hx hy =>
    constructor <;> simp only [rail,eval]
    · intro hh
      rcases Bool.or_eq_true_iff.mp hh with h|h
      · simp [hx.1 h]
      · simp [hy.1 h]
    · intro hh
      have hh' := Bool.and_eq_true_iff.mp hh
      simp [hx.2 hh'.1,hy.2 hh'.2]

theorem rail_exact (t : Nat → Bool) (e : Expr) :
    rail t (fun i => !(t i)) e = (eval t e, !(eval t e)) := by
  induction e with
  | var i => rfl
  | const b => rfl
  | inv x ih => simp [rail,eval,ih]
  | conj x y hx hy =>
    simp only [rail,eval,hx,hy]
    cases eval t x <;> cases eval t y <;> decide
  | disj x y hx hy =>
    simp only [rail,eval,hx,hy]
    cases eval t x <;> cases eval t y <;> decide

theorem signed_union_exclusive (p n q m : Nat → Bool)
    (coherent : ∀ i, (p i || q i) = true → (n i || m i) = false)
    (e : Expr) (hp : (rail p n e).1 = true) (hn : (rail q m e).2 = true) : False := by
  let t := fun i => p i || q i
  have h1 : extendsSigns p n t := by
    intro i; constructor
    · intro h; simp [t,h]
    · intro h; cases ht : t i
      · rfl
      · have hc := coherent i ht
        simp [h] at hc
  have h2 : extendsSigns q m t := by
    intro i; constructor
    · intro h; simp [t,h]
    · intro h; cases ht : t i
      · rfl
      · have hc := coherent i ht
        simp [h] at hc
  have a := (rail_sound p n t h1 e).1 hp
  have b := (rail_sound q m t h2 e).2 hn
  rw [a] at b
  contradiction

theorem rail_swap_inv (p n : Nat → Bool) (e : Expr) :
    (rail p n (.inv e)).1 = (rail p n e).2 := rfl

theorem total_requires_sign (p n : Nat → Bool) (h : ∀ i, (p i || n i) = true) (i : Nat) :
    p i = true ∨ n i = true := Bool.or_eq_true_iff.mp (h i)

#print axioms rail_sound
#print axioms rail_exact
#print axioms signed_union_exclusive
#print axioms rail_swap_inv
#print axioms total_requires_sign
end G1860
