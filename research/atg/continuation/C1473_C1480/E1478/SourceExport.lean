import Diagram
/-! Extract actual nested terms from E1470 and original concrete Q flags.
Flatten unchecked first so rejected branches are also observable; never
equate an unchecked branch with a passing Skolem diagram. -/
namespace ATG.PaperII.PlacedSource1478
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470

def flatten (E:Bits) (hist:List Entry):List Call→Option (List Entry)
  | []=>some hist
  | c::cs=>do
      let F←Eval E (hist.map Prod.snd) c.formula
      let w←Eval E (hist.map Prod.snd) c.challenge
      flatten E (hist++[((F,w),c.reply)]) cs

def E:Bits:=markedCode .decision Hyes
def reply (a:Bool):Reply:=choose Hyes Ftaut 2 1 [a,true]
def f3 (a:Bool):Bits:=if a then Fno else Ftaut
def f4 (b:Bool):Bits:=if b then Ftaut else Fno

theorem flattened_exact (a b:Bool):
    flatten E [] (cacheExample a b)=some [
      ((Ftaut,[]),reply a),((Ftaut,aYes),reply b),
      ((f3 a,[false]),reply false),((f4 b,[false]),reply false)]:=by
  cases a <;> cases b <;> rfl

def consistency (xs:List Entry):Bool:=xs.all (fun x=>xs.all (agree x))

def flags (xs:List Entry):List Bool:=xs.map (fun x=>Q E 2 x.1.1 x.1.2 x.2)

def i (b:Bool):Nat:=if b then 1 else 0

def exportRow (a b:Bool):List Nat:=
  match flatten E [] (cacheExample a b) with
  | none=>[]
  | some xs=>
      [i a,i b] ++ xs.map (fun e=>i (e.1.1==Ftaut)) ++
      (flags xs).map i ++ [i (consistency xs),i (verify E 2 (cacheExample a b))] ++
      xs.map (fun e=>e.2.packed.length)

-- Actual Q logs evaluated by pinned executable checker, not asserted as
-- symbolic reduction of a generic source.
#eval [false,true].flatMap (fun a=>[false,true].map (fun b=>exportRow a b))

theorem selectors_product (a b:Bool):
    i (!a && b)=(1-i a)*i b:=by cases a <;> cases b <;> rfl

theorem cache_eliminates (a b:Bool) (h:a=b):(!a && b)=false:=by subst b;cases a <;> rfl

#print axioms flattened_exact
#print axioms selectors_product
#print axioms cache_eliminates
end ATG.PaperII.PlacedSource1478
