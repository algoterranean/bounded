import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
namespace TensorIPS3063
variable {R : Type} [CommRing R]
def ell (b : Bool) (x : R) : R := if b then x else 1-x
def aval (b : Bool) : R := if b then 1 else 0
theorem factor_boolean (b : Bool) (x : R) :
    ell b x * (x - aval b) = (if b then (1:R) else -1) * (x*x-x) := by
  cases b <;> simp [ell,aval] <;> ring

theorem cubic_telescoping (x y z a b c : R) :
    x*y*z - a*b*c = (x-a)*y*z + a*(y-b)*z + a*b*(z-c) := by ring

def selectSum : List R → R
  | [] => 0
  | x::xs => x + (1-x) * selectSum xs
theorem select_telescoping (xs : List R) :
    selectSum xs = 1 - (xs.map fun x => 1-x).prod := by
  induction xs with
  | nil => simp [selectSum]
  | cons x xs ih =>
    simp only [selectSum,List.map_cons,List.prod_cons,ih]
    ring

theorem local_piece (I p pa boA boB boC DA DB DC : R)
    (h : I*(p-pa)=boA*DA+boB*DB+boC*DC) :
    I*pa = I*p - (boA*DA+boB*DB+boC*DC) := by
  rw [←h]
  ring

variable [Nontrivial R]
theorem no_common_zero {X Y : Type} (c : X → (Y → R) → R) (p : X → Y → R)
    (h0 : ∀ x,c x (fun _ => 0)=0) (h1 : ∀ x,c x (p x)=1)
    (x : X) (h : ∀ y, p x y=0) : False := by
  have eq : p x=(fun _ => 0) := funext h
  have bad := h1 x
  rw [eq,h0 x] at bad
  exact zero_ne_one bad

#print axioms factor_boolean
#print axioms cubic_telescoping
#print axioms select_telescoping
#print axioms local_piece
#print axioms no_common_zero
end TensorIPS3063
