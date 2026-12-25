import GrammarVPVTextbookLK2

/-! Literal formed-source CN (5.37),(5.38),(8.1),(8.2) defining
axiom matrices, with source base-term syntax instead of semantic
function-symbol abbreviations. -/
namespace ATG.GrammarVPVLiteralAxioms
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVFormedRow ATG.GrammarVPVUniversalSourceLK ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section

def ciff {k : Nat} {ctx : Fin k→Ty} (p q : CMatrix k ctx) :=
  cand (.impl p q) (.impl q p)
theorem sat_ciff {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (p q : CMatrix k ctx) :
    satisfies x (realizeMatrix (ciff p q)) ↔
      (satisfies x (realizeMatrix p) ↔ satisfies x (realizeMatrix q)) := by
  rw [ciff,sat_and]
  simp only [realizeMatrix,satisfies]
  tauto

def paramC {k : Nat} {arg : Fin k→Ty} (j : Fin k) : CTerm (k+1) (prepend arg) (arg j) := .var j.succ
def indC {k : Nat} {arg : Fin k→Ty} : CTerm (k+1) (prepend arg) Ty.num := .var 0

def boundC {k : Nat} {arg : Fin k→Ty} (t : Base arg) :=
  ctsubst paramC (baseTerm t)

theorem boundC_value {k : Nat} {arg : Fin k→Ty} (t : Base arg) (x : Env (prepend arg)) :
    eval x (realizeTerm (boundC t))=t.op.run (tail x) := by
  rw [boundC,realize_ctsubst,eval_tsubst]
  exact baseTerm_value _ _

def compC {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
    CTerm (k+1) (prepend arg) Ty.str := .app (.comp p t) paramC
def minC {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
    CTerm (k+1) (prepend arg) Ty.num := .app (.mini p t) paramC

def replaceC {k : Nat} {arg : Fin k→Ty} (a : CTerm (k+1) (prepend arg) Ty.num)
    (j : Fin (k+1)) : CTerm (k+1) (prepend arg) (prepend arg j) :=
  Fin.cases (motive:=fun j=>CTerm (k+1) (prepend arg) (prepend arg j)) a paramC j

theorem replaceC_value {k : Nat} {arg : Fin k→Ty} (x : Env (prepend arg))
    (a : CTerm (k+1) (prepend arg) Ty.num) :
    (fun j=>eval x (realizeTerm (replaceC a j)))=extend (eval x (realizeTerm a)) (tail x) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

def L537 {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
    CMatrix (k+1) (prepend arg) :=
  ciff (.bit indC (compC p t)) (cand (clt indC (boundC t)) p)

theorem L537_std {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg)
    (x : Env (prepend arg)) : satisfies x (realizeMatrix (L537 p t)) := by
  rw [L537,sat_ciff,sat_and,sat_lt,boundC_value]
  simp only [realizeMatrix,ATG.GrammarVPVBase.eval_bit]
  have h := eq537 (predicate (realizeMatrix p)) t.op (tail x) (x 0)
  change rawBit (x 0) ((comp (predicate (realizeMatrix p)) t.op).run (tail x)).val ↔
      (show Nat from x 0)<t.op.run (tail x) ∧ satisfies x (realizeMatrix p)
  unfold predicate at h
  rwa [extend_tail] at h

def L538 {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
    CMatrix (k+1) (prepend arg) :=
  cand (.le (minC p t) (boundC t))
    (cand (.impl (clt (minC p t) (boundC t)) (cmsubst (replaceC (minC p t)) p))
      (.impl (clt indC (minC p t)) (cneg p)))

theorem L538_std {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg)
    (x : Env (prepend arg)) : satisfies x (realizeMatrix (L538 p t)) := by
  rw [L538,sat_and,sat_and]
  have H := eq538 (predicate (realizeMatrix p)) t.op (tail x) (x 0)
  have hmin : eval x (realizeTerm (minC p t))=(boundedMin (predicate (realizeMatrix p)) t.op).run (tail x) := rfl
  refine ⟨?_,?_,?_⟩
  · simp only [realizeMatrix,ATG.GrammarVPVBase.eval_le,boundC_value,hmin]
    exact H.1
  · change satisfies x (realizeMatrix (clt (minC p t) (boundC t)))→satisfies x (realizeMatrix (cmsubst (replaceC (minC p t)) p))
    rw [sat_lt,boundC_value,realize_cmsubst,eval_msubst,replaceC_value,hmin]
    exact H.2.1
  · change satisfies x (realizeMatrix (clt indC (minC p t)))→satisfies x (realizeMatrix (cneg p))
    rw [sat_lt,hmin,sat_neg]
    intro hz
    have hh:=H.2.2 hz
    unfold predicate at hh
    rwa [extend_tail] at hh

-- Actual truncation symbol defined by open comprehension.
abbrev TrArg : Fin 2→Ty := Fin.cases Ty.str (fun _ : Fin 1=>Ty.num)
def truncCode : Code 2 TrArg Ty.str := .comp (.bit (.var 0) (.var 1)) (.sizeVar 1)
def truncArgs (S : Str) (t : Nat) : Env TrArg :=
  fun j=>by
    refine Fin.cases ?_ (fun i=>?_) j
    · exact S
    · refine Fin.cases ?_ (fun i=>Fin.elim0 i) i
      exact t

theorem truncCode_correct (S : Str) (t : Nat) :
    (realizeCode truncCode).run (truncArgs S t)=truncate S t := by
  apply Subtype.ext
  apply canon_ext ((realizeCode truncCode).run _).property (truncate _ _).property
  intro z
  change rawBit z ((comp (predicate (realizeMatrix (.bit (.var 0) (.var 1)))) (Base.sizeVar 1).op).run
    (truncArgs S t)).val ↔ rawBit z (trim (S.val.take t))
  rw [eq537,trim_bit]
  unfold predicate
  simp only [realizeMatrix,ATG.GrammarVPVBase.eval_bit]
  change z<t ∧ rawBit z S.val ↔ rawBit z (S.val.take t)
  unfold rawBit
  by_cases hz : z<t
  · rw [List.getElem?_take_of_lt hz];simp [hz]
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega : (S.val.take t).length≤z)]
    simp [hz]

def truncCArgs {k : Nat} {ctx : Fin k→Ty} (S : CTerm k ctx Ty.str) (t : CTerm k ctx Ty.num) :
    (j : Fin 2)→CTerm k ctx (TrArg j) :=
  fun j=>by
    refine Fin.cases ?_ (fun i=>?_) j
    · exact S
    · exact t

def truncC {k : Nat} {ctx : Fin k→Ty} (S : CTerm k ctx Ty.str) (t : CTerm k ctx Ty.num) :=
  CTerm.app truncCode (truncCArgs S t)

theorem truncC_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (S : CTerm k ctx Ty.str) (t : CTerm k ctx Ty.num) :
    eval x (realizeTerm (truncC S t))=truncate (eval x (realizeTerm S)) (eval x (realizeTerm t)) := by
  change (realizeCode truncCode).run (fun j=>eval x (realizeTerm (truncCArgs S t j)))=_
  have h : (fun j=>eval x (realizeTerm (truncCArgs S t j)))=truncArgs (eval x (realizeTerm S)) (eval x (realizeTerm t)) := by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · rfl
    · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
      rfl
  rw [h,truncCode_correct]

def recC {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
    (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg))
    (a : CTerm (k+1) (prepend arg) Ty.num) : CTerm (k+1) (prepend arg) Ty.str :=
  .app (.recursion g h t) (replaceC a)

def L81 {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
    (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) : CMatrix (k+1) (prepend arg) :=
  .equal (recC g h t zT) (.app g paramC)

def L82 {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
    (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) : CMatrix (k+1) (prepend arg) :=
  let old := recC g h t indC
  let next := CTerm.app h
    (fun j=>Fin.cases (motive:=fun j=>CTerm (k+1) (prepend arg) (StepCtx arg j)) old CTerm.var j)
  .equal (recC g h t (cplus indC oT)) (truncC next (baseTerm t))

theorem L81_std {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
    (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) (x : Env (prepend arg)) :
    satisfies x (realizeMatrix (L81 g h t)) := by
  change (actualRec (realizeCode g) (realizeCode h) t).run (fun j=>eval x (realizeTerm (replaceC zT j)))=
    (realizeCode g).run (tail x)
  rw [replaceC_value]
  exact eq81 (realizeCode g) (callH (realizeCode h)) t.op _

theorem L82_std {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
    (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) (x : Env (prepend arg)) :
    satisfies x (realizeMatrix (L82 g h t)) := by
  simp only [L82,realizeMatrix,satisfies,truncC_value,baseTerm_value]
  change (actualRec (realizeCode g) (realizeCode h) t).run
    (fun j=>eval x (realizeTerm (replaceC (cplus indC oT) j)))=_
  rw [replaceC_value]
  have hh:=eq82 (realizeCode g) (callH (realizeCode h)) t.op (tail x) (x 0)
  rw [show (eval x (realizeTerm (cplus indC oT)) : Nat)=(show Nat from x 0)+1 from rfl]
  refine hh.trans ?_
  change truncate ((realizeCode h).run (extendSort Ty.str ((actualRec (realizeCode g) (realizeCode h) t).run
    (extend (x 0) (tail x))) (extend (x 0) (tail x)))) (t.op.run (extend (x 0) (tail x)))=_
  rw [extend_tail]
  congr 1
  apply congrArg (realizeCode h).run
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · change (actualRec (realizeCode g) (realizeCode h) t).run x=
      (actualRec (realizeCode g) (realizeCode h) t).run (fun j=>eval x (realizeTerm (replaceC indC j)))
    rw [replaceC_value]
    exact (congrArg (actualRec (realizeCode g) (realizeCode h) t).run (extend_tail x)).symm
  · rfl

#print axioms sat_ciff
#print axioms boundC_value
#print axioms replaceC_value
#print axioms L537_std
#print axioms L538_std
#print axioms truncCode_correct
#print axioms truncC_value
#print axioms L81_std
#print axioms L82_std
end
end ATG.GrammarVPVLiteralAxioms
