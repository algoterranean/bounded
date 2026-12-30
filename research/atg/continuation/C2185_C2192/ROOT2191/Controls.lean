namespace ROOT2191Controls
open ROOT2191 D2138Controls
def cases : List (Nat × Nat × Bool) := [
  (1,1,true),
  (51824,2,true),
  (51792,3,true),
  (26536528,2,true),
  (212118096,6,true),
  (0,0,false),
  (0,1,false),
  (1,2,false),
  (1,0,false),
  (1,5,false)
]
#eval (cases.length, cases.all fun (f,w,v) => eagerCode valCode #[f,w] == (if v then 1 else 0))
end ROOT2191Controls
