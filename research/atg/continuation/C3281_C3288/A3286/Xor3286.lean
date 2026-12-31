import NativeERSound2537
namespace A3286
open NativeERSound2537

def seedDB : List Clause := [[(1,false),(1,true)],[(2,false),(2,true)]]
def xorRecords : List Record := [
  .extension 3 (1,true) (1,false),
  .resolution 2 3 (1,true) [(3,false)],
  .extension 4 (1,true) (2,false),
  .extension 5 (1,false) (2,true),
  .extension 6 (4,false) (5,false),
  .resolution 14 10 (5,true) [(2,true),(4,true),(6,true)],
  .resolution 15 6 (4,true) [(1,true),(2,true),(6,true)],
  .resolution 13 11 (5,false) [(6,false),(2,false),(1,true)],
  .resolution 12 8 (4,false) [(6,false),(1,false),(2,true)],
  .resolution 14 9 (5,true) [(1,false),(4,true),(6,true)],
  .resolution 19 7 (4,true) [(2,false),(1,false),(6,true)]
]

theorem xor_row_0 :
 ((run (2,seedDB) xorRecords).map (fun s => s.2[16]?)) = some (some [(1,true),(2,true),(6,true)]) := by decide

theorem xor_row_1 :
 ((run (2,seedDB) xorRecords).map (fun s => s.2[17]?)) = some (some [(6,false),(2,false),(1,true)]) := by decide

theorem xor_row_2 :
 ((run (2,seedDB) xorRecords).map (fun s => s.2[18]?)) = some (some [(6,false),(1,false),(2,true)]) := by decide

theorem xor_row_3 :
 ((run (2,seedDB) xorRecords).map (fun s => s.2[20]?)) = some (some [(2,false),(1,false),(6,true)]) := by decide

theorem xor_swap (p a b : Bool) : Bool.xor (Bool.xor p a) b = Bool.xor (Bool.xor p b) a := by
  cases p <;> cases a <;> cases b <;> decide
theorem xor_cancel (p a : Bool) : Bool.xor (Bool.xor p a) a = p := by
  cases p <;> cases a <;> decide
theorem xor_zero (p : Bool) : Bool.xor p false = p := by cases p <;> decide
theorem xor_suffix (a b x y : Bool) (h:a=b) (g:x=y) : Bool.xor a x = Bool.xor b y := by rw [h,g]
#print axioms xor_row_0
#print axioms xor_row_1
#print axioms xor_row_2
#print axioms xor_row_3
#print axioms xor_swap
#print axioms xor_cancel
#print axioms xor_zero
#print axioms xor_suffix
end A3286
