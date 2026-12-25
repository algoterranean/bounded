import GrammarVPVAllFormedNamed

/-! Capture-avoiding substitution directly on the intrinsic formation
source syntax; proof that its realization commutes with the full
typed substitution in the verified first-order calculus. -/
namespace ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVAllFormedNamed
open ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVProofSemantics ATG.GrammarVPVLanguage
open ATG.GrammarVPVBase
noncomputable section

abbrev CSubs {k n : Nat} (ctx : Fin k→Ty) (dst : Fin n→Ty) :=
  (j : Fin k)→CTerm n dst (ctx j)

def ctsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : {s : Ty}→CTerm k ctx s→CTerm n dst s
  | _,.var j=>sub j
  | _,.app f ts=>.app f (fun j=>ctsubst sub (ts j))

def cmsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : CMatrix k ctx→CMatrix n dst
  | .falsum=>.falsum
  | .equal a b=>.equal (ctsubst sub a) (ctsubst sub b)
  | .le a b=>.le (ctsubst sub a) (ctsubst sub b)
  | .bit a b=>.bit (ctsubst sub a) (ctsubst sub b)
  | .impl a b=>.impl (cmsubst sub a) (cmsubst sub b)

def cweakSub {k : Nat} {ctx : Fin k→Ty} (s : Ty) : CSubs ctx (PushCtx s ctx) :=
  fun j=>.var j.succ

def cliftSub {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (s : Ty) (sub : CSubs ctx dst) : CSubs (PushCtx s ctx) (PushCtx s dst) :=
  fun j=>Fin.cases (motive:=fun j=>CTerm (n+1) (PushCtx s dst) (PushCtx s ctx j))
    (.var 0) (fun i=>ctsubst (cweakSub s) (sub i)) j

def cinstSub {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : CTerm k ctx s) :
    CSubs (PushCtx s ctx) ctx :=
  fun j=>Fin.cases (motive:=fun j=>CTerm k ctx (PushCtx s ctx j)) t CTerm.var j

def cfsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : CFormula ctx→CFormula dst
  | .mat p=>.mat (cmsubst sub p)
  | .impl a b=>.impl (cfsubst sub a) (cfsubst sub b)
  | .all s a=>.all s (cfsubst (cliftSub s sub) a)

def cweaken {k : Nat} {ctx : Fin k→Ty} (s : Ty) (p : CFormula ctx) : CFormula (PushCtx s ctx) :=
  cfsubst (cweakSub s) p

def cinstantiate {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (p : CFormula (PushCtx s ctx)) (t : CTerm k ctx s) : CFormula ctx :=
  cfsubst (cinstSub t) p

theorem realize_ctsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : {s : Ty}→(t : CTerm k ctx s)→
    realizeTerm (ctsubst sub t)=tsubst (fun j=>realizeTerm (sub j)) (realizeTerm t)
  | _,.var j=>rfl
  | _,.app f ts=>by
    simp only [ctsubst,realizeTerm,tsubst]
    exact congrArg (Term.app (realizeCode f)) (funext fun j=>realize_ctsubst sub (ts j))

theorem realize_le_subst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (a b : Term ctx Ty.num) :
    msubst sub (leM a b)=leM (tsubst sub a) (tsubst sub b) := by
  unfold leM
  simp only [msubst,tsubst,oneT]
  congr 2
  · funext j
    have hj : j=0 ∨ j=1 := by
      have h : j.val=0 ∨ j.val=1 := by have :=j.isLt;omega
      exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
    rcases hj with rfl|rfl <;> rfl
  · funext j; exact Fin.elim0 j

theorem realize_bit_subst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (a : Term ctx Ty.num) (b : Term ctx Ty.str) :
    msubst sub (bitM a b)=bitM (tsubst sub a) (tsubst sub b) := by
  unfold bitM
  simp only [msubst,tsubst,oneT]
  congr 2
  · funext j
    refine Fin.cases ?_ (fun i=>?_) j <;> rfl
  · funext j; exact Fin.elim0 j

theorem realize_cmsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : (p : CMatrix k ctx)→
    realizeMatrix (cmsubst sub p)=msubst (fun j=>realizeTerm (sub j)) (realizeMatrix p)
  | .falsum=>rfl
  | .equal a b=>by simp only [cmsubst,realizeMatrix,msubst,realize_ctsubst]
  | .le a b=>by simp only [cmsubst,realizeMatrix,realize_ctsubst,realize_le_subst]
  | .bit a b=>by simp only [cmsubst,realizeMatrix,realize_ctsubst,realize_bit_subst]
  | .impl a b=>by simp only [cmsubst,realizeMatrix,msubst,realize_cmsubst sub a,realize_cmsubst sub b]

theorem realize_lift {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (s : Ty) (sub : CSubs ctx dst) :
    (fun j=>realizeTerm (cliftSub s sub j))=liftSub s (fun i=>realizeTerm (sub i)) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · rfl
  · change realizeTerm (ctsubst (cweakSub s) (sub i))=_
    rw [realize_ctsubst]
    rfl

theorem realize_cfsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) (p : CFormula ctx) :
    realizeFormula (cfsubst sub p)=fsubst (fun j=>realizeTerm (sub j)) (realizeFormula p) := by
  induction p generalizing n with
  | mat p=>simp only [cfsubst,realizeFormula,fsubst,realize_cmsubst]
  | impl a b ha hb=>simp only [cfsubst,realizeFormula,fsubst,ha,hb]
  | all s p ih=>
    simp only [cfsubst,realizeFormula,fsubst,ih,realize_lift]

theorem realize_cweaken {k : Nat} {ctx : Fin k→Ty} (s : Ty) (p : CFormula ctx) :
    realizeFormula (cweaken s p)=weaken s (realizeFormula p) := by
  rw [cweaken,realize_cfsubst]
  rfl

theorem realize_instSub {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : CTerm k ctx s) :
    (fun j=>realizeTerm (cinstSub t j))=instSub (realizeTerm t) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem realize_cinstantiate {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (p : CFormula (PushCtx s ctx)) (t : CTerm k ctx s) :
    realizeFormula (cinstantiate p t)=instantiate (realizeFormula p) (realizeTerm t) := by
  rw [cinstantiate,realize_cfsubst,realize_instSub]
  rfl

#print axioms realize_ctsubst
#print axioms realize_le_subst
#print axioms realize_bit_subst
#print axioms realize_cmsubst
#print axioms realize_lift
#print axioms realize_cfsubst
#print axioms realize_cweaken
#print axioms realize_instSub
#print axioms realize_cinstantiate
end
end ATG.GrammarVPVCodedSubstitution
