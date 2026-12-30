import Lean
namespace RankFollowup
open Lean.Grind

variable {R : Type} [CommRing R]

def leftProduct : List (R × R) → R
  | [] => 1
  | (x, _) :: xs => x * leftProduct xs

def rightProduct : List (R × R) → R
  | [] => 1
  | (_, y) :: xs => y * rightProduct xs

def telescoping : List (R × R) → R
  | [] => 0
  | (x, y) :: xs => (x - y) * leftProduct xs + y * telescoping xs

theorem telescope_exact (xs : List (R × R)) :
    telescoping xs = leftProduct xs - rightProduct xs := by
  induction xs with
  | nil => simp [telescoping, leftProduct, rightProduct, Ring.sub_eq_add_neg]
           grind
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    simp only [telescoping, leftProduct, rightProduct, ih]
    grind

-- Residual-placeholder form. The expression is zero on zero placeholders;
-- and becomes the exact cyclic trace-product residual upon substitution.
def placeholders : List (R × R × R) → R
  | [] => 0
  | (x,y,u) :: xs =>
    u * leftProduct (xs.map (fun z => (z.1,z.2.1))) + y * placeholders xs

theorem placeholders_zero (xs : List (R × R)) :
    placeholders (xs.map (fun (x,y) => (x,y,0))) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    simp only [List.map_cons, placeholders, ih]
    grind

theorem placeholders_exact (xs : List (R × R)) :
    placeholders (xs.map (fun (x,y) => (x,y,x-y))) =
      leftProduct xs - rightProduct xs := by
  rw [← telescope_exact]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    simp only [List.map_cons, placeholders, telescoping, ih]
    have h : List.map (fun z : R × R × R => (z.1,z.2.1))
          (List.map (fun z : R × R => (z.1,z.2,z.1-z.2)) xs) = xs := by
      simp [List.map_map, Function.comp_def]
    rw [h]

#print axioms telescope_exact
#print axioms placeholders_zero
#print axioms placeholders_exact
end RankFollowup
