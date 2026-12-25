import GrammarVPVUniversalSourceLK

/-! Cook--Nguyen native surface connectives and sorted quantifiers
(Def. 4.5--4.6); a finite typed de Bruijn encoding of their free/
bound-variable convention. Primitive atomic predicates are = on
each sort, numerical ≤, and bit membership, on actual formed terms. -/
namespace ATG.GrammarVPVTextbookSyntax
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVAllFormedNamed
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVProofSemantics ATG.GrammarVPVLanguage
open ATG.GrammarVPVAxiomSchemas
noncomputable section

inductive CNFormula : {k : Nat}→(Fin k→Ty)→Type where
  | top {k : Nat} {ctx : Fin k→Ty} : CNFormula ctx
  | bot {k : Nat} {ctx : Fin k→Ty} : CNFormula ctx
  | equal {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) : CNFormula ctx
  | le {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : CNFormula ctx
  | bit {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) (b : CTerm k ctx Ty.str) : CNFormula ctx
  | neg {k : Nat} {ctx : Fin k→Ty} (a : CNFormula ctx) : CNFormula ctx
  | and {k : Nat} {ctx : Fin k→Ty} (a b : CNFormula ctx) : CNFormula ctx
  | or {k : Nat} {ctx : Fin k→Ty} (a b : CNFormula ctx) : CNFormula ctx
  | all {k : Nat} {ctx : Fin k→Ty} (s : Ty) (a : CNFormula (PushCtx s ctx)) : CNFormula ctx
  | ex {k : Nat} {ctx : Fin k→Ty} (s : Ty) (a : CNFormula (PushCtx s ctx)) : CNFormula ctx

def implication {k : Nat} {ctx : Fin k→Ty} (a b : CNFormula ctx) : CNFormula ctx :=
  .or (.neg a) b

def cnSub {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) : CNFormula ctx→CNFormula dst
  | .top=>.top
  | .bot=>.bot
  | .equal a b=>.equal (ctsubst sub a) (ctsubst sub b)
  | .le a b=>.le (ctsubst sub a) (ctsubst sub b)
  | .bit a b=>.bit (ctsubst sub a) (ctsubst sub b)
  | .neg a=>.neg (cnSub sub a)
  | .and a b=>.and (cnSub sub a) (cnSub sub b)
  | .or a b=>.or (cnSub sub a) (cnSub sub b)
  | .all s a=>.all s (cnSub (cliftSub s sub) a)
  | .ex s a=>.ex s (cnSub (cliftSub s sub) a)

def cnWeak {k : Nat} {ctx : Fin k→Ty} (s : Ty) (p : CNFormula ctx) :=
  cnSub (cweakSub s) p
def cnInst {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (p : CNFormula (PushCtx s ctx)) (t : CTerm k ctx s) :=
  cnSub (cinstSub t) p

/-- CN primitive connective lowering to the previously checked
implication/falsum/universal semantic syntax. -/
def lower : {k : Nat}→{ctx : Fin k→Ty}→CNFormula ctx→Formula ctx
  | _,_,.top => Formula.neg (.mat .falsum)
  | _,_,.bot => .mat .falsum
  | _,_,.equal a b => .mat (realizeMatrix (.equal a b))
  | _,_,.le a b => .mat (realizeMatrix (.le a b))
  | _,_,.bit a b => .mat (realizeMatrix (.bit a b))
  | _,_,.neg a => Formula.neg (lower a)
  | _,_,.and a b => Formula.conj (lower a) (lower b)
  | _,_,.or a b => .impl (Formula.neg (lower a)) (lower b)
  | _,_,.all s a => .all s (lower a)
  | _,_,.ex s a => Formula.ex s (lower a)

theorem lower_sub {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : CSubs ctx dst) (p : CNFormula ctx) :
    lower (cnSub sub p)=fsubst (fun j=>realizeTerm (sub j)) (lower p) := by
  induction p generalizing n with
  | top=>rfl
  | bot=>rfl
  | equal a b=>
    simp only [cnSub,lower,fsubst,realizeMatrix,realize_ctsubst,msubst]
  | le a b=>
    simp only [cnSub,lower,fsubst,realizeMatrix,realize_ctsubst,realize_le_subst]
  | bit a b=>
    simp only [cnSub,lower,fsubst,realizeMatrix,realize_ctsubst,realize_bit_subst]
  | neg a ih=>simp only [cnSub,lower,Formula.neg,fsubst,msubst,ih]
  | and a b ha hb=>simp only [cnSub,lower,Formula.conj,Formula.neg,fsubst,msubst,ha,hb]
  | or a b ha hb=>simp only [cnSub,lower,Formula.neg,fsubst,msubst,ha,hb]
  | all s a ih=>simp only [cnSub,lower,fsubst,ih,realize_lift]
  | ex s a ih=>simp only [cnSub,lower,Formula.ex,Formula.neg,fsubst,msubst,ih,realize_lift]

theorem lower_weak {k : Nat} {ctx : Fin k→Ty} (s : Ty) (p : CNFormula ctx) :
    lower (cnWeak s p)=weaken s (lower p) := by rw [cnWeak,lower_sub];rfl

theorem lower_inst {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (p : CNFormula (PushCtx s ctx)) (t : CTerm k ctx s) :
    lower (cnInst p t)=instantiate (lower p) (realizeTerm t) := by
  rw [cnInst,lower_sub,realize_instSub]
  rfl

def cnSat (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (p : CNFormula ctx) : Prop :=
  sat M x (lower p)

theorem cn_top (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) :
    cnSat M x .top := fun h=>h
theorem cn_bot (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) :
    ¬cnSat M x .bot := id

theorem cn_neg (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (p : CNFormula ctx) :
    cnSat M x (.neg p) ↔ ¬cnSat M x p := Iff.rfl

theorem cn_and (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (p q : CNFormula ctx) :
    cnSat M x (.and p q) ↔ cnSat M x p ∧ cnSat M x q := by
  simp only [cnSat,lower,Formula.conj,Formula.neg,sat,satM]
  tauto

theorem cn_or (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (p q : CNFormula ctx) :
    cnSat M x (.or p q) ↔ cnSat M x p ∨ cnSat M x q := by
  simp only [cnSat,lower,Formula.neg,sat,satM]
  tauto

theorem cn_all (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (s : Ty)
    (p : CNFormula (PushCtx s ctx)) :
    cnSat M x (.all s p) ↔ ∀ y : M.carrier s,cnSat M (push M s y x) p := Iff.rfl

theorem cn_ex (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (s : Ty)
    (p : CNFormula (PushCtx s ctx)) :
    cnSat M x (.ex s p) ↔ ∃ y : M.carrier s,cnSat M (push M s y x) p := by
  simp only [cnSat,lower,Formula.ex,Formula.neg,sat,satM]
  exact not_forall_not

theorem cn_weak (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) (s : Ty)
    (v : M.carrier s) (p : CNFormula ctx) :
    cnSat M (push M s v x) (cnWeak s p) ↔ cnSat M x p := by
  unfold cnSat
  rw [lower_weak]
  exact sat_weaken M _ _ _ _

theorem cn_inst (M : Interp) {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (x : IEnv M ctx) (t : CTerm k ctx s) (p : CNFormula (PushCtx s ctx)) :
    cnSat M x (cnInst p t) ↔ cnSat M (push M s (ev M x (realizeTerm t)) x) p := by
  unfold cnSat
  rw [lower_inst]
  exact sat_instantiate M _ _ _

theorem cn_equal (M : Interp) {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (x : IEnv M ctx) (a b : CTerm k ctx s) :
    cnSat M x (.equal a b) ↔ ev M x (realizeTerm a)=ev M x (realizeTerm b) := Iff.rfl

theorem cn_le_congr (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx)
    (a a' b b' : CTerm k ctx Ty.num)
    (ha : ev M x (realizeTerm a)=ev M x (realizeTerm a'))
    (hb : ev M x (realizeTerm b)=ev M x (realizeTerm b')) :
    cnSat M x (.le a b) ↔ cnSat M x (.le a' b') := by
  change M.applyOp ATG.GrammarVPVBase.leOp (fun j=>ev M x (![realizeTerm a,realizeTerm b] j))=_ ↔
    M.applyOp ATG.GrammarVPVBase.leOp (fun j=>ev M x (![realizeTerm a',realizeTerm b'] j))=_
  have he : (fun j=>ev M x (![realizeTerm a,realizeTerm b] j))=
      (fun j=>ev M x (![realizeTerm a',realizeTerm b'] j)) := by
    funext j
    have hj : j=0 ∨ j=1 := by
      have h : j.val=0 ∨ j.val=1 := by have :=j.isLt;omega
      exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
    rcases hj with rfl|rfl
    · exact ha
    · exact hb
  rw [he]

theorem cn_bit_congr (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx)
    (a a' : CTerm k ctx Ty.num) (b b' : CTerm k ctx Ty.str)
    (ha : ev M x (realizeTerm a)=ev M x (realizeTerm a'))
    (hb : ev M x (realizeTerm b)=ev M x (realizeTerm b')) :
    cnSat M x (.bit a b) ↔ cnSat M x (.bit a' b') := by
  unfold cnSat lower
  simp only [realizeMatrix,ATG.GrammarVPVBase.bitM,sat,satM,ev]
  have he : (fun j=>ev M x (Fin.cases (motive:=fun j=>Term ctx (ATG.GrammarVPVBase.NS j))
      (realizeTerm a) (fun _=>realizeTerm b) j)) =
      (fun j=>ev M x (Fin.cases (motive:=fun j=>Term ctx (ATG.GrammarVPVBase.NS j))
      (realizeTerm a') (fun _=>realizeTerm b') j)) := by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · exact ha
    · exact hb
  rw [he]

/-- Translate prior compact open formed matrix syntax into the printed
CN primitive Boolean connective syntax. Implication is ¬A∨B, as in CN. -/
def fromMatrix {k : Nat} {ctx : Fin k→Ty} : CMatrix k ctx→CNFormula ctx
  | .falsum=>.bot
  | .equal a b=>.equal a b
  | .le a b=>.le a b
  | .bit a b=>.bit a b
  | .impl a b=>implication (fromMatrix a) (fromMatrix b)

theorem fromMatrix_correct (M : Interp) {k : Nat} {ctx : Fin k→Ty}
    (x : IEnv M ctx) : (p : CMatrix k ctx)→
    cnSat M x (fromMatrix p) ↔ satM M x (realizeMatrix p)
  | .falsum=>Iff.rfl
  | .equal a b=>Iff.rfl
  | .le a b=>Iff.rfl
  | .bit a b=>Iff.rfl
  | .impl a b=>by
    simp only [fromMatrix,implication,cn_or,cn_neg,realizeMatrix,satM,
      fromMatrix_correct M x a,fromMatrix_correct M x b]
    tauto

def fromCFormula : {k : Nat}→{ctx : Fin k→Ty}→CFormula ctx→CNFormula ctx
  | _,_,.mat p=>fromMatrix p
  | _,_,.impl a b=>implication (fromCFormula a) (fromCFormula b)
  | _,_,.all s a=>.all s (fromCFormula a)

theorem fromCFormula_correct (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx)
    (p : CFormula ctx) : cnSat M x (fromCFormula p) ↔ sat M x (realizeFormula p) := by
  induction p with
  | mat p=>exact fromMatrix_correct M x p
  | impl a b ha hb=>
    simp only [fromCFormula,implication,cn_or,cn_neg,realizeFormula,sat,ha,hb]
    tauto
  | all s a ih=>simp only [fromCFormula,cn_all,realizeFormula,sat,ih]

/-- The literal natural printed-connective N_term, built directly
from the four actual formed decision codes. -/
def textbookNterm : CNFormula EmptyCtx :=
  .neg (.ex Ty.str (.and (fromMatrix formedValidBody)
    (.all Ty.str (implication (fromMatrix formedMarkedBody) (fromMatrix formedAgreeBody)))))

theorem textbookNterm_semantics (M : Interp) :
    cnSat M (fun j=>Fin.elim0 j) textbookNterm ↔
      sat M (fun j=>Fin.elim0 j) (realizeFormula formedSourceNterm) := by
  rw [← fromCFormula_correct]
  simp only [textbookNterm,formedSourceNterm,cNot,cEx,cAnd,fromCFormula,implication,cn_neg,cn_ex,cn_all,cn_and,cn_or,fromMatrix_correct]
  simp only [realizeMatrix,satM]
  push_neg
  simp only [and_true,or_false]
  apply forall_congr'
  intro y
  tauto

#print axioms lower_sub
#print axioms lower_weak
#print axioms lower_inst
#print axioms cn_top
#print axioms cn_bot
#print axioms cn_neg
#print axioms cn_and
#print axioms cn_or
#print axioms cn_all
#print axioms cn_ex
#print axioms cn_weak
#print axioms cn_inst
#print axioms cn_equal
#print axioms cn_le_congr
#print axioms cn_bit_congr
#print axioms fromMatrix_correct
#print axioms fromCFormula_correct
#print axioms textbookNterm_semantics
end
end ATG.GrammarVPVTextbookSyntax
