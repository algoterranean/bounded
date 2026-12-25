import PaperIINativeNamesAssembly
import PaperIILiteralVerifier
/-! Actual bounded-number transition graph of the existing raw CNF
verifier's binary-buffer parser. This graph uses the original unary
name counter and assignment bits; it never chooses SAT witnesses or
assumes grammar correctness. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace ATG.PaperII.FormedVerifierStep
open PaperI.Native PaperI.NativeFormula
open ATG.TwoSorted
open ATG.PaperII.LiteralVerifier
abbrev Bits := PaperI.Native.Bits

def mux (c p q : P) : P :=
  PaperI.NativeFormula.or (PaperI.NativeFormula.and c p)
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not c) q)
def both (p q : P) := PaperI.NativeFormula.and p q
def either (p q : P) := PaperI.NativeFormula.or p q

def idx (n m h w p : E) : E :=
  add (add (add (add (mul (numeral 140) n) (mul (numeral 28) m))
      (mul (numeral 14) h)) (mul (numeral 7) w)) p

def inName (m : E) : P := either (eq m (numeral 2)) (eq m (numeral 3))

def hitP (n m h l : E) : P :=
  either (eq h one) (existsN l fun j=>both (eq (succ j) n)
    (iff (bit j 1) (eq m (numeral 2))))

def wideP (n w l : E) : P := either (eq w one) (eq n l)

def tokenP (n m h w v l k : E) : P :=
  mux (both (eq m zero) (eq v zero)) (eq k (idx zero one zero w zero))
  (mux (both (eq m one) (both (eq v one) (eq h one))) (eq k (idx zero zero zero w zero))
  (mux (both (eq m one) (either (eq v (numeral 2)) (eq v (numeral 3))))
    (eq k (idx zero v h w zero))
  (mux (both (inName m) (both (eq v (numeral 4)) (lt n l)))
    (eq k (idx (succ n) m h w zero))
  (mux (both (inName m) (both (eq v (numeral 5)) (both (lt zero n) (le n l))))
    (mux (hitP n m h l)
      (mux (wideP n w l) (eq k (numeral 49)) (eq k (numeral 42)))
      (mux (wideP n w l) (eq k (numeral 35)) (eq k (numeral 28))))
    (eq k (numeral 112))))))

/-- prev=0,next=1,raw assignment width=2,input bit offset=3.
    String zero is the marked formula, string one the marked assignment.
    All parser auxiliary indices have actual unary bounds. -/
def stepFormula : Formula :=
  let prev:=free 0
  let next:=free 1
  let l:=free 2
  let i:=free 3
  (existsN l fun n=>existsN (numeral 4) fun m=>existsN one fun h=>existsN one fun w=>
    existsN (numeral 6) fun p=>existsN one fun x=>
      both (eq prev (idx n m h w p))
      (both (iff (bit i 0) (eq x one))
        (mux (eq p zero) (eq next (idx n m h w (succ x)))
        (mux (eq p one) (eq next (idx n m h w (add (numeral 3) x)))
        (mux (eq p (numeral 2)) (eq next (idx n m h w (add (numeral 5) x)))
          (existsN (numeral 7) fun v=>
            both (eq (add v (numeral 6)) (add (mul (numeral 2) p) x))
              (tokenP n m h w v l next))))))) 0

def muxS (c p q : Prop) := (c∧p)∨(¬c∧q)

def tokenSpec (a : Bits) (n m h w v l k : Nat) : Prop :=
  let H:=h=1 ∨ ∃ j≤l,j+1=n ∧ ((mark a).getD j false=true ↔ m=2)
  let W:=w=1 ∨ n=l
  muxS (m=0 ∧ v=0) (k=28+7*w)
  (muxS (m=1 ∧ v=1 ∧ h=1) (k=7*w)
  (muxS (m=1 ∧ (v=2 ∨ v=3)) (k=28*v+14*h+7*w)
  (muxS ((m=2 ∨ m=3) ∧ v=4 ∧ n<l) (k=140*(n+1)+28*m+14*h+7*w)
  (muxS ((m=2 ∨ m=3) ∧ v=5 ∧ 0<n ∧ n≤l)
    (muxS H (muxS W (k=49) (k=42)) (muxS W (k=35) (k=28))) (k=112)))))

def stepSpec (a F : Bits) (prev next l i : Nat) : Prop :=
  ∃ n≤l, ∃ m≤4, ∃ h≤1, ∃ w≤1, ∃ p≤6, ∃ x≤1,
    prev=140*n+28*m+14*h+7*w+p ∧
    ((mark F).getD i false=true ↔ x=1) ∧
    muxS (p=0) (next=140*n+28*m+14*h+7*w+(1+x))
      (muxS (p=1) (next=140*n+28*m+14*h+7*w+(3+x))
        (muxS (p=2) (next=140*n+28*m+14*h+7*w+(5+x))
          (∃ v≤7,v+6=2*p+x ∧ tokenSpec a n m h w v l next)))

def stepEnv (prev next l i : Nat) : NEnv listModel :=
  fun j=>if j=0 then prev else if j=1 then next else if j=2 then l else i

def stepStrings (F a : Bits) : SEnv listModel := fun j=>if j=0 then mark F else mark a

theorem mux_truth (c p q : Prop) [Decidable c] :
    (c∧p)∨(¬c∧q) ↔ if c then p else q := by by_cases h:c <;> simp [h]

theorem step_formula_exact (a F : Bits) (prev next l i : Nat) :
    Eval listModel (stepEnv prev next l i) (stepStrings F a) stepFormula ↔ stepSpec a F prev next l i := by
  classical
  simp [stepFormula,stepSpec,stepEnv,stepStrings,tokenP,idx,inName,hitP,wideP,mux,both,either,
    Eval,evalTerm,listModel,existsN,eq,le,lt,bit,iff,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,imp,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,free,push,
    tokenSpec,muxS,Nat.lt_iff_le_and_ne,←iff_def,Nat.add_comm]

#print axioms mux_truth
#print axioms step_formula_exact
end ATG.PaperII.FormedVerifierStep
