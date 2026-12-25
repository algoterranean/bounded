import PaperIVVerifierInitCircuit1088
import PaperIVBalancedCompose1080

/-! Actual typed strictly-prior gate compiler for elementary Boolean
expression trees. Each new gate is appended with literal prior operand
indices; no evaluator premise is supplied. This is the reusable adapter
for the layered native verifier network. -/
namespace ATG.PaperIVExprProgram1089
open ATG.PaperIVVerifier1088 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open SparsePLSPoint

def widenOp {n k l:Nat} (g:Op (Output n k)) (j:Fin l) : Op (Fin n⊕Fin (k+j.val)) :=
  mapOp (fun o=>match o with
    | .inl i=>.inl i
    | .inr i=>.inr ⟨i.val,by omega⟩) g

def snocProgram {n k:Nat} (G:Program n k) (g:Op (Output n k)) : Program n (k+1) :=
  fun i=>Fin.addCases (motive:=fun i=>Op (Fin n⊕Fin i.val)) (fun j=>G j) (fun j=>widenOp g j) i

theorem snoc_old_gate {n k:Nat} (G:Program n k) (g:Op (Output n k)) (a:Fin n→Bool) (i:Fin k) :
    evalGate (snocProgram G g) true a (Fin.castAdd 1 i)=evalGate G true a i := by
  apply (Nat.strongRecOn (motive:=fun j:Nat=>∀ i:Fin k,i.val=j→
    evalGate (snocProgram G g) true a (Fin.castAdd 1 i)=evalGate G true a i) i.val) _ i rfl
  intro j ih i hi
  rw [evalGate_exact,evalGate_exact,snocProgram,Fin.addCases_left]
  congr 1
  funext f
  cases f with
  | inl f=>rfl
  | inr f=>
    change evalGate (snocProgram G g) true a
      (Fin.castAdd 1 (⟨f.val,f.isLt.trans i.isLt⟩:Fin k))=evalGate G true a ⟨f.val,f.isLt.trans i.isLt⟩
    exact ih f.val (hi ▸ f.isLt) _ rfl

def outValue {n k:Nat} (G:Program n k) (a:Fin n→Bool) (o:Output n k) : Bool :=
  valuation G true a (outputWire o)

theorem snoc_old_output {n k:Nat} (G:Program n k) (g:Op (Output n k)) (a:Fin n→Bool) (o:Output n k) :
    outValue (snocProgram G g) a (oldOutput 1 o)=outValue G a o := by
  cases o with
  | inl i=>rfl
  | inr i=>exact snoc_old_gate G g a i

def lastOutput (n k:Nat) : Output n (k+1) := .inr (Fin.natAdd k (0:Fin 1))

theorem snoc_new_output {n k:Nat} (G:Program n k) (g:Op (Output n k)) (a:Fin n→Bool) :
    outValue (snocProgram G g) a (lastOutput n k)=g.eval true (outValue G a) := by
  change evalGate (snocProgram G g) true a (Fin.natAdd k (0:Fin 1))=_
  rw [evalGate_exact,snocProgram,Fin.addCases_right,widenOp,mapOp_eval]
  congr 1
  funext o
  cases o with
  | inl i=>rfl
  | inr j=>
    change evalGate (snocProgram G g) true a (Fin.castAdd 1 j)=evalGate G true a j
    exact snoc_old_gate G g a j

structure Compiled (n:Nat) where
  gates:Nat
  G:Program n gates
  out:Output n gates

def value {n:Nat} (C:Compiled n) (a:Fin n→Bool):Bool := outValue C.G a C.out

def emptyProgram (n:Nat):Program n 0 := fun i=>Fin.elim0 i

def constCompiled (n:Nat) (b:Bool):Compiled n :=
  ⟨1,snocProgram (emptyProgram n) (if b then .one else .zero),lastOutput n 0⟩
def varCompiled {n:Nat} (i:Fin n):Compiled n := ⟨0,emptyProgram n,.inl i⟩

def appendGate {n:Nat} (C:Compiled n) (g:Op (Output n C.gates)) : Compiled n :=
  ⟨C.gates+1,snocProgram C.G g,lastOutput n C.gates⟩

theorem appendGate_value {n:Nat} (C:Compiled n) (g:Op (Output n C.gates)) (a:Fin n→Bool) :
    value (appendGate C g) a=g.eval true (outValue C.G a) :=
  snoc_new_output C.G g a

def join {n:Nat} (A B:Compiled n):Compiled n :=
  ⟨A.gates+B.gates,appendProgram A.G B.G Sum.inl,oldOutput B.gates A.out⟩

def leftWire {n:Nat} (A B:Compiled n) : Output n (join A B).gates := oldOutput B.gates A.out
def rightWire {n:Nat} (A B:Compiled n) : Output n (join A B).gates := newOutput Sum.inl B.out

theorem join_left {n:Nat} (A B:Compiled n) (a:Fin n→Bool) :
    outValue (join A B).G a (leftWire A B)=value A a :=
  append_output_old A.G B.G Sum.inl true a A.out

theorem join_right {n:Nat} (A B:Compiled n) (a:Fin n→Bool) :
    outValue (join A B).G a (rightWire A B)=value B a := by
  exact append_output_new A.G B.G Sum.inl true a B.out

def negCompiled {n:Nat} (A:Compiled n):Compiled n := appendGate A (.neg A.out)
def andCompiled {n:Nat} (A B:Compiled n):Compiled n :=
  appendGate (join A B) (.and (leftWire A B) (rightWire A B))
def orCompiled {n:Nat} (A B:Compiled n):Compiled n :=
  negCompiled (andCompiled (negCompiled A) (negCompiled B))

theorem const_value (n:Nat) (b:Bool) (a:Fin n→Bool) : value (constCompiled n b) a=b := by
  change outValue (snocProgram (emptyProgram n) (if b then .one else .zero)) a (lastOutput n 0)=b
  rw [snoc_new_output]
  cases b <;> rfl
theorem var_value {n:Nat} (i:Fin n) (a:Fin n→Bool) : value (varCompiled i) a=a i := rfl
theorem neg_value {n:Nat} (A:Compiled n) (a:Fin n→Bool) : value (negCompiled A) a= !(value A a) := by
  rw [negCompiled,appendGate_value]
  change addF (value A a) true=_
  cases value A a <;> rfl
theorem and_value {n:Nat} (A B:Compiled n) (a:Fin n→Bool) : value (andCompiled A B) a= (value A a && value B a) := by
  rw [andCompiled,appendGate_value]
  change mulF (outValue (join A B).G a (leftWire A B)) (outValue (join A B).G a (rightWire A B))=_
  rw [join_left,join_right]
  rfl
theorem or_value {n:Nat} (A B:Compiled n) (a:Fin n→Bool) : value (orCompiled A B) a= (value A a || value B a) := by
  rw [orCompiled,neg_value,and_value,neg_value,neg_value]
  cases value A a <;> cases value B a <;> rfl

def compile {n:Nat} : Expr (Fin n)→Compiled n
  | .constant b=>constCompiled n b
  | .var i=>varCompiled i
  | .neg f=>negCompiled (compile f)
  | .and f g=>andCompiled (compile f) (compile g)
  | .or f g=>orCompiled (compile f) (compile g)

theorem compile_exact {n:Nat} (f:Expr (Fin n)) (a:Fin n→Bool) :
    value (compile f) a=f.eval a := by
  induction f <;> simp [compile,Expr.eval,const_value,var_value,neg_value,and_value,or_value, *]

theorem compile_size {n:Nat} (f:Expr (Fin n)) : (compile f).gates≤4*f.size := by
  induction f <;> simp [compile,constCompiled,varCompiled,negCompiled,andCompiled,orCompiled,appendGate,join,Expr.size] <;> omega

end ATG.PaperIVExprProgram1089
