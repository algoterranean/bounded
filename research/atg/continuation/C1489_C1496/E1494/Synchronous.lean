import Diagram
/-! Actual original distinct-pair Skolem reply choices and ordinary
selector/equality ground terms, before any signed collapse. -/
namespace ATG.PaperII.Synchronous1494
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470

def E:Bits:=markedCode .decision Hyes
def reply (a:Bool):Reply:=choose Hyes Ftaut 2 1 [a,true]
def rs (a b:Bool):List Reply:=[reply a,reply b]
def A:Expr:=.take 1 (.witness 0)
def B:Expr:=.take 1 (.witness 1)
def zero:Expr:=.literal [false]
def one:Expr:=.literal [true]
def andAB:Expr:=.ifHead A B zero

def equal (x y:Expr):Expr:=
  .ifHead x (.ifHead y one zero) (.ifHead y zero one)

-- Fresh Skolem mixing: select one of the two actual earlier complete
-- challenge pairs using its actual prior witness bit. The chosen full
-- reply is the cached genuine reply for that pair, not a fabricated one.
def selectedChallenge:Expr:=.ifHead A (.literal []) (.literal aYes)
def selectedReply (a b:Bool):Reply:=if a then reply a else reply b

def initial (a b:Bool):List Call:=[
  ⟨.literal Ftaut,.literal [],reply a⟩,
  ⟨.literal Ftaut,.literal aYes,reply b⟩]

def full (a b:Bool):List Call:=
  initial a b++[⟨.literal Ftaut,selectedChallenge,selectedReply a b⟩]

def i (a:Bool):Nat:=if a then 1 else 0

def observed (a b:Bool) (term:Expr):Nat:=
  match Eval E (rs a b) term with
  | some [x]=>i x
  | _=>2

theorem observed_and (a b:Bool):observed a b andAB=i (a&&b):=by
  cases a <;> cases b <;> rfl

theorem observed_eq (a b:Bool):observed a b (equal A B)=i (a==b):=by
  cases a <;> cases b <;> rfl

theorem actual_query_selector (a b:Bool):
    Eval E (rs a b) selectedChallenge=some (if a then [] else aYes):=by
  cases a <;> rfl

theorem actual_skolem_selector (a b:Bool):
    (selectedReply a b).assignment=[if a then a else b,true]:=by
  cases a <;> rfl

def values (a b:Bool):List Nat:=
  [i a,i b,observed a b zero,observed a b one,observed a b A,observed a b B,
    observed a b andAB,observed a b (equal A B),observed a b (equal A A),
    i ((selectedReply a b).assignment.headD false),i (verify E 2 (full a b))]

#eval [false,true].flatMap (fun a=>[false,true].map (fun b=>values a b))

-- Actual arbitrary-width tautological witness domain, each bit appears.
def taut (n:Nat):Bits:=ATG.PaperII.encodeCNF ((List.range n).map (fun j=>[⟨j,true⟩,⟨j,false⟩]))
def words:Nat→List Bits
  | 0=>[[]]
  | n+1=>(words n).flatMap (fun w=>[false::w,true::w])

def actualValid (n:Nat) (w:Bits):Bool:=
  let F:=taut n
  let r:=choose Hyes F 2 1 (mark w)
  Q E 2 F [] r && Q E 2 F aYes r

#eval (List.range 4).map (fun n=>(words n).map (fun w=>i (actualValid n w)))

#print axioms observed_and
#print axioms observed_eq
#print axioms actual_query_selector
#print axioms actual_skolem_selector
end ATG.PaperII.Synchronous1494
