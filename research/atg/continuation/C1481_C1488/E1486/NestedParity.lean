import Diagram
/-! Exact actual native nested parity diagram: four distinct initial
Skolem challenge pairs, then three coupled checks of prior YES
witnesses. No formula-only cache. -/
namespace ATG.PaperII.SignedParity1486
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470

def E:Bits:=markedCode .decision Hyes
def rep (a:Bool):Reply:=choose Hyes Ftaut 2 1 [a,true]
def challenges:List Bits:=[[],[true,true],[false],[true]]
def lateChallenge:Bits:=[false,false]
def bitExpr (x:Bool):Expr:=.literal [x]

def xorExpr (i j:Nat):Expr:=
  .ifHead (.witness i) (.ifHead (.witness j) (bitExpr false) (bitExpr true))
    (.ifHead (.witness j) (bitExpr true) (bitExpr false))

def relationExpr (i j:Nat) (want:Bool):Expr:=
  .ifHead (xorExpr i j) (.literal (if want then Ftaut else Fno))
    (.literal (if want then Fno else Ftaut))

def init (a b c d:Bool):List Call:=[
  ⟨.literal Ftaut,.literal [],rep a⟩,
  ⟨.literal Ftaut,.literal [true,true],rep b⟩,
  ⟨.literal Ftaut,.literal [false],rep c⟩,
  ⟨.literal Ftaut,.literal [true],rep d⟩]

def query (i j:Nat) (want:Bool):Call:=
  ⟨relationExpr i j want,.literal lateChallenge,rep false⟩

def chain (a b c d r s t:Bool):List Call:=
  init a b c d++[query 0 1 r,query 1 2 s,query 2 3 t]

def cycle (a b c d r s t:Bool) (want:Bool):List Call:=
  chain a b c d r s t++[query 0 3 want]

def flatten (hist:List Entry):List Call→Option (List Entry)
  | []=>some hist
  | k::ks=>do
      let F←Eval E (hist.map Prod.snd) k.formula
      let w←Eval E (hist.map Prod.snd) k.challenge
      flatten (hist++[((F,w),k.reply)]) ks

def ff (a b want:Bool):Bits:=if xor a b=want then Ftaut else Fno

theorem flat_chain (a b c d r s t:Bool):
    flatten [] (chain a b c d r s t)=some [
      ((Ftaut,[]),rep a),((Ftaut,[true,true]),rep b),
      ((Ftaut,[false]),rep c),((Ftaut,[true]),rep d),
      ((ff a b r,lateChallenge),rep false),
      ((ff b c s,lateChallenge),rep false),
      ((ff c d t,lateChallenge),rep false)]:=by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> cases t <;> rfl

def i (x:Bool):Nat:=if x then 1 else 0

/-- First-stage-preserving coordinates: a freely chosen gauge bit and
three local residual signatures. Invertible without a search; no actual
verifier outcome consulted. -/
def signature (a b c d r s t:Bool):Bool×Bool×Bool×Bool:=
  (a,xor (xor a b) r,xor (xor b c) s,xor (xor c d) t)

def unsignature (a u v w r s t:Bool):Bool×Bool×Bool×Bool:=
  let b:=xor (xor a r) u
  let c:=xor (xor b s) v
  let d:=xor (xor c t) w
  (a,b,c,d)

theorem signature_inverse (a b c d r s t:Bool):
    let (x,u,v,w):=signature a b c d r s t
    unsignature x u v w r s t=(a,b,c,d):=by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> cases t <;> rfl

theorem unsignature_inverse (a u v w r s t:Bool):
    let (x,b,c,d):=unsignature a u v w r s t
    signature x b c d r s t=(a,u,v,w):=by
  cases a <;> cases u <;> cases v <;> cases w <;> cases r <;> cases s <;> cases t <;> rfl

/-- Actual first-stage free-bit suffix flips, independent of success:
each toggles just one residual signature and preserves the others. -/
theorem flip_first (a b c d r s t:Bool):
    let (x,u,v,w):=signature a b c d r s t
    signature a (!b) (!c) (!d) r s t=(x,!u,v,w):=by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> cases t <;> rfl

theorem flip_second (a b c d r s t:Bool):
    let (x,u,v,w):=signature a b c d r s t
    signature a b (!c) (!d) r s t=(x,u,!v,w):=by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> cases t <;> rfl

theorem flip_third (a b c d r s t:Bool):
    let (x,u,v,w):=signature a b c d r s t
    signature a b c (!d) r s t=(x,u,v,!w):=by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> cases t <;> rfl

theorem closing_parity (a b c d:Bool):
    xor a d=xor (xor (xor a b) (xor b c)) (xor c d):=by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Only ten distinct actual checker entries occur across the entire
source family; compute native Q once per entry, then exact lookup. -/
def entries:List Entry:=
  challenges.flatMap (fun w=>[false,true].map (fun a=>((Ftaut,w),rep a)))++
  [((Ftaut,lateChallenge),rep false),((Fno,lateChallenge),rep false)]

def table:List (Entry×Bool):=entries.map (fun e=>(e,Q E 2 e.1.1 e.1.2 e.2))

def lookup (e:Entry):List (Entry×Bool)→Option Bool
  | []=>none
  | (k,b)::xs=>if k=e then some b else lookup e xs

theorem lookup_sound (e:Entry) (xs:List Entry) (b:Bool)
    (h:lookup e (xs.map (fun k=>(k,Q E 2 k.1.1 k.1.2 k.2)))=some b):
    Q E 2 e.1.1 e.1.2 e.2=b:=by
  induction xs with
  | nil=>simp [lookup] at h
  | cons k xs ih=>
    simp only [List.map_cons,lookup] at h
    split at h
    · rename_i he;subst k;exact Option.some.inj h
    · exact ih h

def coh (xs:List Entry):Bool:=xs.all (fun x=>xs.all (agree x))
def row (T:List (Entry×Bool)) (a b c d:Bool) (cs:List Call):List Nat:=
  match flatten [] cs with
  | none=>[]
  | some xs=>
      let vals:=xs.map (fun e=>lookup e T)
      [i a,i b,i c,i d] ++ vals.map (fun x=>if x=some true then 1 else if x=some false then 0 else 2) ++ [i (coh xs)]

def candidates:List (Bool×Bool×Bool×Bool):=
  [false,true].flatMap (fun a=>[false,true].flatMap (fun b=>[false,true].flatMap (fun c=>[false,true].map (fun d=>(a,b,c,d)))))

-- First line is representative full actual verifier cross-check; second
-- and third are exact native table evaluation on source term DAG rows.
#eval (verify E 2 (chain false false true true false true false),
       verify E 2 (chain true false true true false true false),
       verify E 2 (cycle false false true true false true false false))
#eval let T:=table; candidates.map (fun (a,b,c,d)=>row T a b c d (chain a b c d false true false))
#eval let T:=table; candidates.map (fun (a,b,c,d)=>row T a b c d (cycle a b c d false true false false))

#print axioms flat_chain
#print axioms signature_inverse
#print axioms unsignature_inverse
#print axioms lookup_sound
#print axioms flip_first
#print axioms flip_second
#print axioms flip_third
#print axioms closing_parity
end ATG.PaperII.SignedParity1486
