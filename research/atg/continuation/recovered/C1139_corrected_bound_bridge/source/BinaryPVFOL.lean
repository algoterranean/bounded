import BinaryPVCompositional
import BinaryPVGrammarProjection

/-! Literal first-order formulas in the formed binary PV function language,
with typed finite contexts and actual one-sort quantifiers. -/
namespace ATG.BinaryPVFOL
open ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVCut
open ATG.BinaryPVCompositional ATG.NonstandardArithmetic
noncomputable section
set_option maxHeartbeats 1000000

structure Structure where
  Carrier : Type
  func : {n:Nat}→Code n→(Fin n→Carrier)→Carrier
  le : Carrier→Carrier→Prop

abbrev Env (M:Structure)(n:Nat):=Fin n→M.Carrier
def extend {A:Type} {n:Nat}(a:A)(x:Fin n→A):Fin (n+1)→A:=Fin.cases a x

def value (M:Structure) : {n:Nat}→Term n→Env M n→M.Carrier
  | _,.var i,x=>x i
  | _,.app f t,x=>M.func f (fun i=>value M (t i) x)

inductive Form : Nat→Type
  | falsum {n:Nat}:Form n
  | eq {n:Nat}:Term n→Term n→Form n
  | le {n:Nat}:Term n→Term n→Form n
  | imp {n:Nat}:Form n→Form n→Form n
  | and {n:Nat}:Form n→Form n→Form n
  | or {n:Nat}:Form n→Form n→Form n
  | not {n:Nat}:Form n→Form n
  | all {n:Nat}:Form (n+1)→Form n
  | some {n:Nat}:Form (n+1)→Form n

def Holds (M:Structure): {n:Nat}→Env M n→Form n→Prop
  | _,_,.falsum=>False
  | _,x,.eq a b=>value M a x=value M b x
  | _,x,.le a b=>M.le (value M a x) (value M b x)
  | _,x,.imp a b=>Holds M x a→Holds M x b
  | _,x,.and a b=>Holds M x a∧Holds M x b
  | _,x,.or a b=>Holds M x a∨Holds M x b
  | _,x,.not a=>¬Holds M x a
  | _,x,.all a=>∀ y:M.Carrier,Holds M (extend y x) a
  | _,x,.some a=>∃ y:M.Carrier,Holds M (extend y x) a

def truth {n:Nat}:Form n:=.not .falsum

def standardStructure:Structure where
  Carrier:=Nat
  func:=evalCode
  le:=Nat.le

def cutStructure:Structure where
  Carrier:=BNum
  func:=cutCode
  le:=fun a b=>leM a.val b.val

theorem standard_value : {n:Nat}→(t:Term n)→(x:Args n)→
    value standardStructure t x=evalTerm t x
  | _,.var _,_=>rfl
  | _,.app f ts,x=>by
    change evalCode f _=evalCode f _
    congr 1
    funext j
    exact standard_value (ts j) x

theorem cut_value : {n:Nat}→(t:Term n)→(x:BArgs n)→
    value cutStructure t x=cutTerm t x
  | _,.var j,x=>(cutTerm_var j x).symm
  | _,.app f ts,x=>by
    rw [cutTerm_app]
    change cutCode f _=cutCode f _
    congr 1
    funext j
    exact cut_value (ts j) x

def embedOpen {n:Nat}:OpenFormula n→Form n
  | .falsum=>.falsum
  | .eq a b=>.eq a b
  | .le a b=>.le a b
  | .not p=>.not (embedOpen p)
  | .and p q=>.and (embedOpen p) (embedOpen q)
  | .or p q=>.or (embedOpen p) (embedOpen q)
  | .imp p q=>.imp (embedOpen p) (embedOpen q)

theorem standard_open {n:Nat}(p:OpenFormula n)(x:Args n):
    Holds standardStructure x (embedOpen p)↔standardEval x p:=by
  induction p <;> simp_all only [Holds,embedOpen,standardEval,standard_value]
  rfl

theorem cut_open {n:Nat}(p:OpenFormula n)(x:BArgs n):
    Holds cutStructure x (embedOpen p)↔cutEval x p:=by
  induction p <;> simp_all only [Holds,embedOpen,cutEval,cut_value]
  rfl

def renameTerm {n m:Nat}(r:Fin n→Fin m):Term n→Term m
  | .var j=>.var (r j)
  | .app f ts=>.app f (fun j=>renameTerm r (ts j))

theorem value_rename (M:Structure):{n m:Nat}→(r:Fin n→Fin m)→(t:Term n)→(x:Env M m)→
    value M (renameTerm r t) x=value M t (x∘r)
  | _,_,_,.var _,_=>rfl
  | _,_,r,.app f ts,x=>by
    change M.func f _=M.func f _
    congr 1
    funext j
    exact value_rename M r (ts j) x

def weaken {n:Nat}(t:Term n):Term (n+1):=renameTerm Fin.succ t
theorem value_weaken (M:Structure){n:Nat}(t:Term n)(x:Env M n)(y:M.Carrier):
    value M (weaken t) (extend y x)=value M t x:=by
  rw [weaken,value_rename]
  rfl

#print axioms standard_value
#print axioms cut_value
#print axioms standard_open
#print axioms cut_open
#print axioms value_rename
#print axioms value_weaken
end
end ATG.BinaryPVFOL
