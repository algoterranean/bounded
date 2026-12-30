import Std
namespace ATG.Block3204

def sumI : List Int → Int
  | [] => 0
  | a :: as => a + sumI as

def prodI : List Int → Int
  | [] => 1
  | a :: as => a * prodI as

theorem sum_append (a b : List Int) :
    sumI (a ++ b) = sumI a + sumI b := by
  induction a with
  | nil => simp [sumI]
  | cons x xs ih => simp [sumI, ih, Int.add_assoc]

theorem sum_scale (a : Int) (b : List Int) :
    sumI (b.map (a * ·)) = a * sumI b := by
  induction b with
  | nil => simp [sumI]
  | cons x xs ih => simp [sumI, ih, Int.mul_add]

def cart (A B : List Int) : List Int :=
  A.flatMap fun a => B.map (a * ·)

theorem cart_sum (A B : List Int) :
    sumI (cart A B) = sumI A * sumI B := by
  induction A with
  | nil => simp [cart, sumI]
  | cons a as ih =>
    simp only [cart, List.flatMap_cons, sum_append, sum_scale, sumI]
    change a * sumI B + sumI (cart as B) = (a + sumI as) * sumI B
    rw [ih, Int.add_mul]

/-- Each block path-list contains the products of its edges. A list of
    independent block path-lists expands to the path-list of concatenations. -/
def paths : List (List Int) → List Int
  | [] => [1]
  | A :: As => cart A (paths As)

theorem paths_sum (blocks : List (List Int)) :
    sumI (paths blocks) = prodI (blocks.map sumI) := by
  induction blocks with
  | nil => simp [paths, sumI, prodI]
  | cons a as ih => simp [paths, cart_sum, ih, prodI]

theorem group_boundaries (all : List (List (List Int))) :
    sumI (all.flatMap paths) =
      sumI (all.map fun blocks => prodI (blocks.map sumI)) := by
  induction all with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.map_cons,sum_append,sumI,paths_sum,ih]

#print axioms sum_append
#print axioms sum_scale
#print axioms cart_sum
#print axioms paths_sum
#print axioms group_boundaries
end ATG.Block3204
