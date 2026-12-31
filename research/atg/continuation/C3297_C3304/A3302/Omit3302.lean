import NativeERSound2537
namespace A3302
open NativeERSound2537
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def initial : List Clause := [[(1,false),(2,true)],[(2,false),(1,true)],[(3,false),(3,true)],[(4,false),(4,true)]]
def omitRecords : List Record := [
  .extension 5 (1,true) (1,false),
  .resolution 4 5 (1,true) [(5,false)],
  .extension 6 (3,true) (5,true),
  .extension 7 (6,true) (4,true),
  .weakening 12 [(7,false),(3,true),(4,true),(5,true)],
  .resolution 11 8 (6,true) [(7,false),(3,true)],
  .weakening 15 [(7,false),(4,false),(3,true),(5,true)],
  .resolution 14 16 (4,true) [(7,false),(3,true),(5,true)],
  .weakening 12 [(7,false),(3,false),(4,true),(5,true)],
  .resolution 11 9 (6,true) [(7,false),(5,true)],
  .weakening 19 [(7,false),(4,false),(3,false),(5,true)],
  .resolution 18 20 (4,true) [(7,false),(3,false),(5,true)],
  .resolution 17 21 (3,true) [(7,false),(5,true)],
  .weakening 7 [(5,false),(3,true),(4,true),(7,true)],
  .weakening 7 [(5,false),(4,false),(3,true),(7,true)],
  .resolution 23 24 (4,true) [(5,false),(3,true),(7,true)],
  .weakening 7 [(5,false),(3,false),(4,true),(7,true)],
  .weakening 7 [(5,false),(4,false),(3,false),(7,true)],
  .resolution 26 27 (4,true) [(5,false),(3,false),(7,true)],
  .resolution 25 28 (3,true) [(5,false),(7,true)],
  .resolution 7 22 (5,false) [(7,false)],
  .extension 8 (1,true) (7,false),
  .extension 9 (1,false) (7,true),
  .extension 10 (8,false) (9,false),
  .resolution 39 35 (9,true) [(7,true),(8,true),(10,true)],
  .resolution 40 31 (8,true) [(1,true),(7,true),(10,true)],
  .resolution 41 30 (7,true) [(1,true),(10,true)],
  .weakening 42 [(1,true),(2,true),(10,true)],
  .weakening 0 [(1,false),(2,true),(10,true)],
  .resolution 43 44 (1,true) [(2,true),(10,true)],
  .weakening 1 [(10,false),(2,false),(1,true)],
  .resolution 37 33 (8,false) [(10,false),(1,false),(7,true)],
  .resolution 47 30 (7,true) [(10,false),(1,false)],
  .weakening 48 [(10,false),(2,false),(1,false)],
  .resolution 46 49 (1,true) [(10,false),(2,false)]
]
theorem omitted_product_zero :
    ((run (4,initial) omitRecords).map (fun s=>s.2[30]?))=some (some [(7,false)]) := by decide

theorem omitted_fold_left :
    ((run (4,initial) omitRecords).map (fun s=>s.2[45]?))=some (some [(2,true),(10,true)]) := by decide

theorem omitted_fold_right :
    ((run (4,initial) omitRecords).map (fun s=>s.2[50]?))=some (some [(10,false),(2,false)]) := by decide

/-- The chronological deletion invariant for arbitrary many term slots. -/
def dense (p : Bool) : List (Bool × Bool) → Bool
| [] => p
| x::xs => dense (Bool.xor p x.2) xs
def sparse (p : Bool) : List (Bool × Bool) → Bool
| [] => p
| x::xs => sparse (if x.1 then Bool.xor p x.2 else p) xs

theorem skip_zero (xs : List (Bool × Bool)) (p : Bool)
    (h : ∀ x ∈ xs, x.1=false → x.2=false) : dense p xs=sparse p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, y.1=false → y.2=false := by
      intro y hy; exact h y (by simp [hy])
    rcases x with ⟨b,v⟩
    cases hb:b
    · have hv : v=false := h (b,v) (by simp) hb
      subst v
      cases p <;> simpa [dense,sparse,hb] using ih _ ht
    · simpa [dense,sparse,hb] using ih (Bool.xor p v) ht

#print axioms omitted_product_zero
#print axioms omitted_fold_left
#print axioms omitted_fold_right
#print axioms skip_zero
end A3302
