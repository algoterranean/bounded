import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace ATG.Root1503Rect

def tag (i:Nat):Bits:=List.replicate i false ++ [true]
def bitReply (x:Bool):Reply:=choose Hyes Ftaut 2 1 [x,true]
def index (bs:List Bool):Nat := bs.foldr (fun b r=> (if b then 1 else 0)+2*r) 0
def tree (bad:List Bool→Bool) (pref:List Bool) : List Nat → Expr
  | []=>.literal (if bad pref then Fno else Ftaut)
  | i::is=>.ifHead (.witness i) (tree bad (pref++[true]) is) (tree bad (pref++[false]) is)
def row (xs:List Bool):Nat:=index (xs.take 3)
def col (xs:List Bool):Nat:=index (xs.drop 3)
def stageBad (xs:List Bool):Bool:=decide (7≤row xs) || decide (3≤col xs)
def b1 (xs:List Bool):Bool:=(row xs==0||row xs==1)&&(col xs==0||col xs==1)
def b2 (xs:List Bool):Bool:=(row xs==1||row xs==2)&&(col xs==2)
def calls (xs:List Bool):List Call:=
  (xs.zipIdx.map (fun (x,i)=>⟨.literal Ftaut,.literal (tag i),bitReply x⟩)) ++
  [stageBad,b1,b2].map (fun f=>⟨tree f [] [0,1,2,3,4],.literal [],bitReply false⟩)
def E:Bits:=markedCode .decision Hyes
#eval ([[false,false,false,false,false],[true,false,false,false,true],[false,true,true,true,false],[true,true,true,false,false]]:List (List Bool)).map (fun xs=>(row xs,col xs,verify E 2 ((calls xs).take 6),verify E 2 (calls xs)))
end ATG.Root1503Rect
