import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace ATG.Root1487
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
def clauseExpr : List Lit → Expr
  | [] => .literal Fno
  | (i,positive)::rest =>
    if positive then .ifHead (.witness i) (.literal Ftaut) (clauseExpr rest)
    else .ifHead (.witness i) (clauseExpr rest) (.literal Ftaut)
def inputReply (x:Bool):Reply:=choose Hyes Ftaut 2 1 [x,true]
def tag (i:Nat):Bits:=List.replicate i false ++ [true]
def actualCalls (xs:List Bool) (f:CNF):List Call:=
  (xs.zipIdx.map (fun (x,i)=>⟨.literal Ftaut,.literal (tag i),inputReply x⟩)) ++
  f.map (fun c=>⟨clauseExpr c,.literal [],inputReply false⟩)
def actualCheck (xs:List Bool) (f:CNF):Bool:=
  verify (markedCode .decision Hyes) 2 (actualCalls xs f)
def valLit (xs:List Bool) (l:Lit):Bool:=xs[l.1]?.getD false == l.2
def expected (xs:List Bool) (f:CNF):Bool:=f.all (fun cl=>cl.any (valLit xs))
def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).flatMap (fun xs=>[false::xs,true::xs])
def tests : List CNF :=
  [[],[[]],[[(0,true)]],[[(0,false)]],
   [[(0,true),(1,false)],[(1,true),(2,true)],[(0,false),(2,false)]],
   [[(0,true)],[(0,false)]],
   [[(0,true),(1,true),(2,true)]],
   [[(0,true),(0,false)],[(1,false),(2,true)]]]
#eval (tests.map (fun f=>(bitWords 3).countP (fun xs=>actualCheck xs f)))
#eval ((tests.map (fun f=>(bitWords 3).all (fun xs=>actualCheck xs f==expected xs f))).all id)
#eval (bitWords 3).map (fun xs=>(xs,actualCheck xs [[(0,true),(1,false)],[(1,true),(2,true)],[(0,false),(2,false)]]))
end ATG.Root1487
