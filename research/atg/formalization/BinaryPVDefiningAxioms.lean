import BinaryPVBaseAxioms

/-! Lead-argument renumbering of the complete Def. 2.2 formed symbol
defining axioms. All four bounded notation-recursion axioms are literal
open formulas in the actual intrinsic binary language. -/
namespace ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 1000000

def vars (n:Nat):Fin n→Term n:=Term.var
def yVar (n:Nat):Term (n+1):=.var 0
def xVars (n:Nat):Fin n→Term (n+1):=fun j=>.var j.succ

def appY {n:Nat}(f:Code (n+1))(u:Term (n+1)):Term (n+1):=
  .app f (Fin.cases u (xVars n))
def appStep {n:Nat}(f:Code (n+2))(u v:Term (n+1)):Term (n+1):=
  .app f (Fin.cases u (Fin.cases v (xVars n)))
def appBase {n:Nat}(f:Code n):Term (n+1):=.app f (xVars n)

theorem eval_appY {n:Nat}(f:Code (n+1))(y:Term (n+1))(x:Args (n+1)):
    evalTerm (appY f y) x=evalCode f (push (evalTerm y x) (tail x)):=by
  change evalCode f _=_
  congr 1
  funext j
  cases j using Fin.cases <;>rfl

theorem eval_appStep {n:Nat}(f:Code (n+2))(u v:Term (n+1))(x:Args (n+1)):
    evalTerm (appStep f u v) x=evalCode f (push (evalTerm u x) (push (evalTerm v x) (tail x))):=by
  change evalCode f _=_
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;>rfl

theorem eval_appBase {n:Nat}(f:Code n)(x:Args (n+1)):
    evalTerm (appBase f) x=evalCode f (tail x):=rfl

theorem eval_notation_push {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Args n)(y:Nat):
    evalCode (.notation g h0 h1 b) (push y x)=
      recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) x y:=by
  rw [evalCode,push_tail,push_zero]

def termAxiom {n:Nat}(t:Term n):OpenFormula n:=
  .eq (.app (.compose t) (vars n)) t

def notationAxioms {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1)):List (OpenFormula (n+1)):=
  let f:=Code.notation g h0 h1 b
  let y:=yVar n
  let fy:=appY f y
  let hzero:=appBase g
  let heven:=appStep h0 fy y
  let hodd:=appStep h1 fy y
  let even:=mul two y
  let odd:=succ even
  [ .le fy (appY b y),
    .imp (.le hzero (appY b z)) (.eq (appY f z) hzero),
    .imp (.and (.not (.eq y z)) (.le heven (appY b even))) (.eq (appY f even) heven),
    .imp (.le hodd (appY b odd)) (.eq (appY f odd) hodd) ]

theorem termAxiom_standard {n:Nat}(t:Term n)(x:Args n):standardEval x (termAxiom t):=rfl

theorem notationAxioms_standard {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (p:OpenFormula (n+1))(hp:p∈notationAxioms g h0 h1 b)(x:Args (n+1)):
    standardEval x p:=by
  simp only [notationAxioms,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  all_goals simp only [standardEval,eval_appY,eval_appStep,eval_appBase,eval_notation_push,
    yVar,z,one,two,mul,succ,evalTerm,evalCode,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one]
  · exact recValue_bound _ _ _ _ _ _
  · exact recValue_zero _ _ _ _ _
  · intro h
    exact recValue_even _ _ _ _ _ _ h.1 h.2
  · exact recValue_odd _ _ _ _ _ _

theorem termAxiom_cut {n:Nat}(t:Term n)(x:BArgs n):cutEval x (termAxiom t):=
  universal_open_transfer _ (termAxiom_standard t) x

theorem notationAxioms_cut {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (p:OpenFormula (n+1))(hp:p∈notationAxioms g h0 h1 b)(x:BArgs (n+1)):
    cutEval x p:=universal_open_transfer p (notationAxioms_standard g h0 h1 b p hp) x

/-- All defining code families, base axioms and literal open PIND are
simultaneously sound in this actual binary length cut. This theorem
does not yet identify a concrete grammar-decoder function code. -/
theorem actual_binary_PV_model :
    (∀ p∈basic12,∀ x:BArgs 2,cutEval x p) ∧
    (∀ n(t:Term n)(x:BArgs n),cutEval x (termAxiom t)) ∧
    (∀ n(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(p:OpenFormula (n+1)),
      p∈notationAxioms g h0 h1 b→∀ x:BArgs (n+1),cutEval x p) ∧
    (∀ n(p:OpenFormula (n+1))(x:BArgs n),
      cutEval (pushB zeroB x) p→
      (∀ y:BNum,cutEval (pushB (halfB y) x) p→cutEval (pushB y x) p)→
      ∀ y:BNum,cutEval (pushB y x) p):=
  ⟨basic_cut,fun _=>termAxiom_cut,fun _=>notationAxioms_cut,fun _=>cut_open_PIND⟩

#print axioms eval_appY
#print axioms eval_appStep
#print axioms eval_appBase
#print axioms eval_notation_push
#print axioms termAxiom_standard
#print axioms notationAxioms_standard
#print axioms termAxiom_cut
#print axioms notationAxioms_cut
#print axioms actual_binary_PV_model
end
end ATG.BinaryPVDefiningAxioms
