import NativeERSound2537
namespace A3278
open NativeERSound2537

def posDB : List Clause := [[(1,true)],[(2,true)],[(3,true)]]
def negDB : List Clause := [[(1,false),(2,false),(3,false)]]
def prodDefs : List Record :=
  [.extension 4 (1,true) (2,true),.extension 5 (4,true) (3,true)]

def posRows : List Record := prodDefs ++
  [.resolution 5 0 (1,false) [(4,true),(2,false)],
   .resolution 9 1 (2,false) [(4,true)],
   .resolution 8 10 (4,false) [(5,true),(3,false)],
   .resolution 11 2 (3,false) [(5,true)]]

def negRows : List Record := prodDefs ++
  [.resolution 0 1 (1,false) [(2,false),(3,false),(4,false)],
   .resolution 7 2 (2,false) [(3,false),(4,false)],
   .resolution 8 5 (3,false) [(4,false),(5,false)],
   .resolution 9 4 (4,false) [(5,false)]]

/-- The actual historical decoded checker accepts the entire local seed macro,
    ending in the correct signed product clause, not an UNSAT assertion. -/
theorem positive_product_macro :
    ((run (3,posDB) posRows).map (fun s => s.2.getLast?)) = some (some [(5,true)]) := by decide

theorem negative_product_macro :
    ((run (3,negDB) negRows).map (fun s => s.2.getLast?)) = some (some [(5,false)]) := by decide

theorem positive_macro_fresh :
    ((run (3,posDB) posRows).map Prod.fst)=some 5 := by decide
theorem negative_macro_fresh :
    ((run (3,negDB) negRows).map Prod.fst)=some 5 := by decide

/-- Semantic exactness of the literal source constraint, independent of proof
    generation and for arbitrary factor input valuations. -/
theorem positive_constraint (a b c : Bool) :
    (a && b && c)=true ↔ a=true ∧ b=true ∧ c=true := by
  cases a <;> cases b <;> cases c <;> decide
theorem negative_constraint (a b c : Bool) :
    (a && b && c)=false ↔ a=false ∨ b=false ∨ c=false := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms positive_product_macro
#print axioms negative_product_macro
#print axioms positive_macro_fresh
#print axioms negative_macro_fresh
#print axioms positive_constraint
#print axioms negative_constraint
end A3278
