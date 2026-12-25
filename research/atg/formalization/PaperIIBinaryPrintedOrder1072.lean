import PaperIIBinaryPrintedAxioms1072

/-! The printed argument order (x...,y) and (x...,y,z) can be used
through actual composed symbols, not an appeal to external equality on N.
The following theorem holds in every model of the formed axioms. -/
namespace ATG.PaperII.BinaryPrintedOrder1072
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 1000000

def AxTruth (M:Structure):Prop :=
  ∀ {n:Nat}(p:Form n),Ax p→∀ x:Env M n,Holds M x p

theorem comp_eq (M:Structure)(h:AxTruth M){n:Nat}(t:Term n)(x:Env M n):
    M.func (.compose t) x=value M t x:=by
  exact h _ (.term t) x

def rotBTerm {n:Nat}(b:Code (n+1)):Term (n+1):=
  .app b (Fin.snoc (fun j=>.var j.succ) (.var 0))

def rotHTerm {n:Nat}(h:Code (n+2)):Term (n+2):=
  .app h (Fin.snoc (Fin.snoc (fun j=>.var j.succ.succ) (.var 1)) (.var 0))

def rotB {n:Nat}(b:Code (n+1)):Code (n+1):=.compose (rotBTerm b)
def rotH {n:Nat}(h:Code (n+2)):Code (n+2):=.compose (rotHTerm h)

theorem rotB_eq (M:Structure)(ha:AxTruth M){n:Nat}(b:Code (n+1))(x:Env M n)(y:M.Carrier):
    M.func (rotB b) (extend y x)=M.func b (Fin.snoc x y):=by
  rw [rotB,comp_eq M ha]
  change M.func b _=_
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j=>?_) j
  · simp [rotBTerm,value,extend]
  · simp [rotBTerm,value,extend]

theorem rotH_eq (M:Structure)(ha:AxTruth M){n:Nat}(h:Code (n+2))(x:Env M n)(y z:M.Carrier):
    M.func (rotH h) (extend z (extend y x))=M.func h (Fin.snoc (Fin.snoc x y) z):=by
  rw [rotH,comp_eq M ha]
  change M.func h _=_
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j=>?_) j
  · simp [rotHTerm,value,extend]
  · refine Fin.lastCases ?_ (fun j=>?_) j
    · simp only [Fin.snoc_castSucc,Fin.snoc_last,value]
      rfl
    · simp [rotHTerm,value,extend]

def outTerm {n:Nat}(f:Code (n+1)):Term (n+1):=
  .app f (Fin.cases (.var (Fin.last n)) (fun j=>.var j.castSucc))

def printRec {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1)):Code (n+1):=
  .compose (outTerm (.notation g (rotH h0) (rotH h1) (rotB b)))

theorem printRec_eq (M:Structure)(ha:AxTruth M){n:Nat}(g:Code n)(h0 h1:Code (n+2))
    (b:Code (n+1))(x:Env M n)(y:M.Carrier):
    M.func (printRec g h0 h1 b) (Fin.snoc x y)=M.func (.notation g (rotH h0) (rotH h1) (rotB b)) (extend y x):=by
  rw [printRec,comp_eq M ha]
  change M.func _ _=_
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>simp [outTerm,value,extend]
  | succ j=>simp [outTerm,value,extend]

def mz (M:Structure):M.Carrier:=M.func .zero Fin.elim0
def mS (M:Structure)(a:M.Carrier):M.Carrier:=M.func .succ (fun _=>a)
def m2 (M:Structure)(a:M.Carrier):M.Carrier:=M.func .mul ![mS M (mS M (mz M)),a]

def leadRec (M:Structure){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (x:Env M n)(y:M.Carrier):M.Carrier:=M.func (.notation g h0 h1 b) (extend y x)

theorem val_appY (M:Structure){n:Nat}(f:Code (n+1))(u:Term (n+1))(x:Env M n)(y:M.Carrier):
    value M (appY f u) (extend y x)=M.func f (extend (value M u (extend y x)) x):=by
  change M.func f _=_
  congr 1
  funext j
  cases j using Fin.cases <;>rfl

theorem val_appStep (M:Structure){n:Nat}(f:Code (n+2))(u v:Term (n+1))(x:Env M n)(y:M.Carrier):
    value M (appStep f u v) (extend y x)=M.func f
      (extend (value M u (extend y x)) (extend (value M v (extend y x)) x)):=by
  change M.func f _=_
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases <;>rfl

theorem val_appBase (M:Structure){n:Nat}(f:Code n)(x:Env M n)(y:M.Carrier):
    value M (appBase f) (extend y x)=M.func f x:=rfl

theorem val_zero (M:Structure){n:Nat}(x:Env M n):value M z x=mz M:=by
  change M.func .zero _=M.func .zero _
  congr 1
  funext j
  exact Fin.elim0 j
theorem val_succ (M:Structure){n:Nat}(x:Env M n)(t:Term n):value M (succ t) x=mS M (value M t x):=rfl
theorem val_mul (M:Structure){n:Nat}(x:Env M n)(a b:Term n):value M (mul a b) x=M.func .mul ![value M a x,value M b x]:=by
  change M.func .mul _=M.func .mul _
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    have hj:j=0:=Fin.eq_zero j
    subst j
    rfl

theorem lead_guards (M:Structure)(ha:AxTruth M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (x:Env M n)(y:M.Carrier):
    M.le (leadRec M g h0 h1 b x y) (M.func b (extend y x)) ∧
    (M.le (M.func g x) (M.func b (extend (mz M) x))→
     leadRec M g h0 h1 b x (mz M)=M.func g x) ∧
    (y≠mz M ∧ M.le (M.func h0 (extend (leadRec M g h0 h1 b x y) (extend y x)))
         (M.func b (extend (m2 M y) x))→
     leadRec M g h0 h1 b x (m2 M y)=M.func h0 (extend (leadRec M g h0 h1 b x y) (extend y x))) ∧
    (M.le (M.func h1 (extend (leadRec M g h0 h1 b x y) (extend y x)))
         (M.func b (extend (mS M (m2 M y)) x))→
     leadRec M g h0 h1 b x (mS M (m2 M y))=M.func h1 (extend (leadRec M g h0 h1 b x y) (extend y x))) := by
  let f:=Code.notation g h0 h1 b
  let v:=yVar n
  let fv:=appY f v
  let g0:=appBase g
  let e:=mul two v
  let o:=succ e
  let hE:=appStep h0 fv v
  let hO:=appStep h1 fv v
  have hb:=ha _ (.notation g h0 h1 b (.le fv (appY b v)) (by simp [notationAxioms,f,v,fv])) (extend y x)
  have hz:=ha _ (.notation g h0 h1 b (.imp (.le g0 (appY b z)) (.eq (appY f z) g0)) (by simp [notationAxioms,f,g0])) (extend y x)
  have he:=ha _ (.notation g h0 h1 b (.imp (.and (.not (.eq v z)) (.le hE (appY b e))) (.eq (appY f e) hE)) (by simp [notationAxioms,f,v,fv,e,hE])) (extend y x)
  have ho:=ha _ (.notation g h0 h1 b (.imp (.le hO (appY b o)) (.eq (appY f o) hO)) (by simp [notationAxioms,f,v,fv,e,o,hO])) (extend y x)
  simp only [f,v,fv,g0,e,o,hE,hO,embedOpen,Holds,val_appY,val_appStep,val_appBase,val_zero,val_succ,val_mul,two,one,yVar,value] at hb hz he ho
  exact ⟨hb,hz,he,ho⟩

def F (M:Structure){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Env M n)(y:M.Carrier):M.Carrier:=
  M.func (printRec g h0 h1 b) (Fin.snoc x y)
def H (M:Structure){n:Nat}(h:Code (n+2))(x:Env M n)(y z:M.Carrier):M.Carrier:=
  M.func h (Fin.snoc (Fin.snoc x y) z)
def B (M:Structure){n:Nat}(b:Code (n+1))(x:Env M n)(y:M.Carrier):M.Carrier:=
  M.func b (Fin.snoc x y)

/-- All four equations of the source's displayed bounded notation
schema, in the printed argument order, are valid in every actual model
of the checked formed axioms. In particular guarded overflow handling
is not strengthened or restricted in the translation. -/
theorem printed_guards (M:Structure)(ha:AxTruth M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (x:Env M n)(y:M.Carrier):
    M.le (F M g h0 h1 b x y) (B M b x y) ∧
    (M.le (M.func g x) (B M b x (mz M))→F M g h0 h1 b x (mz M)=M.func g x) ∧
    (y≠mz M ∧ M.le (H M h0 x y (F M g h0 h1 b x y)) (B M b x (m2 M y))→
     F M g h0 h1 b x (m2 M y)=H M h0 x y (F M g h0 h1 b x y)) ∧
    (M.le (H M h1 x y (F M g h0 h1 b x y)) (B M b x (mS M (m2 M y)))→
     F M g h0 h1 b x (mS M (m2 M y))=H M h1 x y (F M g h0 h1 b x y)):=by
  have h:=lead_guards M ha g (rotH h0) (rotH h1) (rotB b) x y
  unfold F B H
  simp only [printRec_eq M ha,leadRec,rotB_eq M ha,rotH_eq M ha] at h ⊢
  exact h

#print axioms comp_eq
#print axioms rotB_eq
#print axioms rotH_eq
#print axioms printRec_eq
#print axioms val_appY
#print axioms val_appStep
#print axioms val_appBase
#print axioms val_zero
#print axioms val_succ
#print axioms val_mul
#print axioms lead_guards
#print axioms printed_guards
end
end ATG.PaperII.BinaryPrintedOrder1072
