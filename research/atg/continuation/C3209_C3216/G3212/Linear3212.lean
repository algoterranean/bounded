import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace ATG.Linear3212
variable {R : Type*} [CommRing R]

def total : List R → R
  | [] => 0
  | a::as => a + total as

def prod : List R → R
  | [] => 1
  | a::as => a * prod as

def terms : List (R × R) → List R
  | [] => []
  | (a,b)::xs => (a-b)*prod (xs.map Prod.snd) :: (terms xs).map (a * ·)

theorem total_scale (a : R) (xs : List R) :
    total (xs.map (a * ·)) = a * total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.map_cons,total,ih,total,mul_add]

theorem product_difference (xs : List (R × R)) :
    prod (xs.map Prod.fst) - prod (xs.map Prod.snd) = total (terms xs) := by
  induction xs with
  | nil => simp [prod,terms,total]
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    simp only [List.map_cons,prod,terms,total,total_scale,← ih]
    ring

/-- Direct contribution to the reverse adjoint across one multiplication. -/
theorem reverse_product_step (xs : List (R × R)) (alpha : R) :
    alpha * (prod (xs.map Prod.fst) - prod (xs.map Prod.snd)) =
      total ((terms xs).map (alpha * ·)) := by
  rw [total_scale,product_difference]

theorem total_append (a b : List R) : total (a++b)=total a+total b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,add_assoc]

/-- Replacement of a single pending contribution by edge contributions does
    not change the invariant. Reverse topological order iterates this law. -/
theorem pending_replace (left right edges : List R) (alpha delta : R)
    (h : delta = total edges) :
    total (left ++ [alpha*delta] ++ right) =
      total (left ++ edges.map (alpha * ·) ++ right) := by
  simp [total_append,total,total_scale,h]

theorem coefficient_split (x y a b : R) :
    (a+b)*x + (a-b)*y = a*(x+y)+b*(x-y) := by ring

#print axioms total_scale
#print axioms product_difference
#print axioms reverse_product_step
#print axioms total_append
#print axioms pending_replace
#print axioms coefficient_split
end ATG.Linear3212
