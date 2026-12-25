import GrammarVPVFormedRawCYK

/-! All four exact named decisions are now genuine intrinsic formed
codes. Literal fully formed source sentence and syntactic
independence in the code-generated VPV theory. -/
namespace ATG.GrammarVPVAllFormedNamed
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVNamed
open ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower ATG.GrammarVPVTheory
open ATG.GrammarVPVFormedValid ATG.GrammarVPVFormedRawCYK ATG.GrammarVPVProofSemantics ATG.GrammarVPVLK
open ATG.GrammarVPVSchemes
noncomputable section
set_option maxHeartbeats 1800000

structure Names where
  one : Op 0 (fun _=>Ty.num) Ty.num
  valid : Op 1 Sctx Ty.num
  marked : Op 1 Sctx Ty.num
  cyk : Op 2 RawArg Ty.num
  p2 : Op 1 Sctx Ty.num

structure SameRun (a b : Names) : Prop where
  one : ∀ x,a.one.run x=b.one.run x
  valid : ∀ x,a.valid.run x=b.valid.run x
  marked : ∀ x,a.marked.run x=b.marked.run x
  cyk : ∀ x,a.cyk.run x=b.cyk.run x
  p2 : ∀ x,a.p2.run x=b.p2.run x

def oneTerm {k : Nat} {ctx : Fin k→Ty} (n : Names) : Term ctx Ty.num := .app n.one Fin.elim0
def validBody (n : Names) : Matrix OneStr := .equal (.app n.valid (fun _=>.var 0)) (oneTerm n)
def markedBody (n : Names) : Matrix TwoStr := .equal (.app n.marked (fun _=>.var 0)) (oneTerm n)
def agreeBody (n : Names) : Matrix TwoStr :=
  .equal (.app n.cyk ![(Term.var (ctx:=TwoStr) 1 : Term TwoStr Ty.str),(Term.var (ctx:=TwoStr) 0 : Term TwoStr Ty.str)]) (.app n.p2 (fun _=>.var 0))
def namedSentence (n : Names) : Formula EmptyCtx :=
  Formula.neg (Formula.ex Ty.str (Formula.conj (.mat (validBody n))
    (.all Ty.str (.mat (.impl (markedBody n) (agreeBody n))))))

theorem app_std_congr {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty} {res : Ty}
    (f g : Op n arg res) (h : ∀ x,f.run x=g.run x) (x : Env ctx)
    (ts : (j : Fin n)→Term ctx (arg j)) :
    eval x (.app f ts)=eval x (.app g ts) := h _

theorem app_cut_congr {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty} {res : Ty}
    (f g : Op n arg res) (h : ∀ x,f.run x=g.run x) (x : (j : Fin k)→CutCar (ctx j))
    (ts : (j : Fin n)→Term ctx (arg j)) :
    ceval x (.app f ts)=ceval x (.app g ts) := capply_extensional f g h _

theorem namedStd_congr (a b : Names) (h : SameRun a b) :
    truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (namedSentence a) ↔
      truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (namedSentence b) := by
  unfold namedSentence
  change (¬truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _)) ↔
    (¬truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _))
  rw [truth_ex,truth_ex]
  apply not_congr
  apply exists_congr
  intro G
  rw [truth_conj,truth_conj]
  apply and_congr
  · simp only [truth,validBody,satisfies,oneTerm]
    rw [app_std_congr a.valid b.valid h.valid,app_std_congr a.one b.one h.one]
  · simp only [truth,satisfies,markedBody,agreeBody,oneTerm]
    apply forall_congr'
    intro F
    rw [app_std_congr a.marked b.marked h.marked,app_std_congr a.one b.one h.one,
      app_std_congr a.cyk b.cyk h.cyk,app_std_congr a.p2 b.p2 h.p2]

theorem namedCut_congr (a b : Names) (h : SameRun a b) :
    ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (namedSentence a) ↔
      ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (namedSentence b) := by
  unfold namedSentence
  change (¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _)) ↔
    (¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _))
  rw [ctruth_ex,ctruth_ex]
  apply not_congr
  apply exists_congr
  intro G
  rw [ctruth_conj,ctruth_conj]
  apply and_congr
  · simp only [ctruth,validBody,csatisfies,oneTerm]
    rw [app_cut_congr a.valid b.valid h.valid,app_cut_congr a.one b.one h.one]
  · simp only [ctruth,csatisfies,markedBody,agreeBody,oneTerm]
    apply forall_congr'
    intro F
    rw [app_cut_congr a.marked b.marked h.marked,app_cut_congr a.one b.one h.one,
      app_cut_congr a.cyk b.cyk h.cyk,app_cut_congr a.p2 b.p2 h.p2]

def legacy : Names := ⟨one,valid,marked,cyk,p2⟩
def formed : Names := ⟨realizeCode Code.one,realizeCode validCode,realizeCode markedCode,
  realizeCode rawCYKCode,realizeCode powerCode⟩

theorem tuple2 {A : Type} (x : Fin 2→A) : x=![x 0,x 1] := by
  funext j
  have hj : j=0 ∨ j=1 := by
    have h : j.val=0 ∨ j.val=1 := by have :=j.isLt;omega
    exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
  rcases hj with rfl|rfl <;> rfl

theorem formed_same : SameRun formed legacy := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x;rfl
  · intro x
    rw [ATG.GrammarVPVCodedLK.tuple1 x]
    exact validCode_correct _
  · intro x
    rw [ATG.GrammarVPVCodedLK.tuple1 x]
    exact marked_code_correct _
  · intro x
    rw [tuple2 x]
    exact rawCYKCode_correct _ _
  · intro x
    rw [ATG.GrammarVPVCodedLK.tuple1 x]
    exact power_code_correct _

theorem legacy_sentence : namedSentence legacy=N_term := rfl

/-- Genuine formed-code full formula syntax: no operation symbols other
than the finite intrinsic CN Code symbols may occur in its matrices. -/
inductive CFormula : {k : Nat}→(Fin k→Ty)→Type where
  | mat {k : Nat} {ctx : Fin k→Ty} (p : CMatrix k ctx) : CFormula ctx
  | impl {k : Nat} {ctx : Fin k→Ty} (a b : CFormula ctx) : CFormula ctx
  | all {k : Nat} {ctx : Fin k→Ty} (s : Ty) (a : CFormula (Fin.cases s ctx)) : CFormula ctx

def cNot {k : Nat} {ctx : Fin k→Ty} (a : CFormula ctx) := CFormula.impl a (.mat .falsum)
def cAnd {k : Nat} {ctx : Fin k→Ty} (a b : CFormula ctx) := cNot (.impl a (cNot b))
def cEx {k : Nat} {ctx : Fin k→Ty} (s : Ty) (a : CFormula (Fin.cases s ctx)) : CFormula ctx :=
  cNot (.all s (cNot a))

def realizeFormula : {k : Nat}→{ctx : Fin k→Ty}→CFormula ctx→Formula ctx
  | _,_,.mat p=>.mat (realizeMatrix p)
  | _,_,.impl a b=>.impl (realizeFormula a) (realizeFormula b)
  | _,_,.all s p=>.all s (realizeFormula p)

def formedValidBody : CMatrix 1 OneStr :=
  .equal (.app validCode (fun _=>.var 0)) oT
def formedMarkedBody : CMatrix 2 TwoStr :=
  .equal (.app markedCode (fun _=>.var 0)) oT
def formedAgreeBody : CMatrix 2 TwoStr :=
  .equal (.app rawCYKCode ![(CTerm.var 1 : CTerm 2 TwoStr Ty.str),(CTerm.var 0 : CTerm 2 TwoStr Ty.str)])
    (.app powerCode (fun _=>.var 0))

def formedSourceNterm : CFormula EmptyCtx :=
  cNot (cEx Ty.str (cAnd (.mat formedValidBody)
    (.all Ty.str (.mat (.impl formedMarkedBody formedAgreeBody)))))

theorem realize_empty {k : Nat} {ctx : Fin k→Ty} :
    (fun j : Fin 0=>realizeTerm (Fin.elim0 j : CTerm k ctx Ty.num))=
      (Fin.elim0 : Fin 0→Term ctx Ty.num) := by
  funext j; exact Fin.elim0 j

theorem realize_two :
    (fun j : Fin 2=>realizeTerm (![(CTerm.var 1 : CTerm 2 TwoStr Ty.str),
      (CTerm.var 0 : CTerm 2 TwoStr Ty.str)] j))=
      ![(Term.var 1 : Term TwoStr Ty.str),(Term.var 0 : Term TwoStr Ty.str)] := by
  funext j
  have hj : j=0 ∨ j=1 := by
    have h : j.val=0 ∨ j.val=1 := by have :=j.isLt;omega
    exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
  rcases hj with rfl|rfl <;> rfl

theorem formedSource_realization :
    realizeFormula formedSourceNterm=namedSentence formed := by
  simp only [formedSourceNterm,cNot,cEx,cAnd,realizeFormula,formedValidBody,formedMarkedBody,formedAgreeBody,
    namedSentence,Formula.neg,Formula.ex,Formula.conj,validBody,markedBody,agreeBody,oneTerm,formed,
    realizeMatrix,oT,realizeTerm,realize_empty,realize_two]

theorem formedSource_std : truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j)
    (realizeFormula formedSourceNterm) := by
  rw [formedSource_realization,namedStd_congr formed legacy formed_same,legacy_sentence]
  exact expanded_independent.2.2.1

theorem formedSource_cut_false : ¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j)
    (realizeFormula formedSourceNterm) := by
  rw [formedSource_realization,namedCut_congr formed legacy formed_same,legacy_sentence]
  exact expanded_independent.2.2.2

/-- No conditional formation or soundness hypothesis remains:
actual formed source sentence, kernel-checked source-level syntax
interpretation, actual code-generated VPV axioms, actual sorted LK
calculus, and two genuine contrasting models. -/
theorem formedSource_independent :
    ¬Provable CodedVPV (realizeFormula formedSourceNterm) ∧
      ¬Provable CodedVPV (Formula.neg (realizeFormula formedSourceNterm)) := by
  constructor
  · intro d
    exact formedSource_cut_false ((sat_cut _ _).mp (theorem_sound Cut coded_models_cut d))
  · intro d
    exact ((sat_std _ _).mp (theorem_sound Std coded_models_std d)) formedSource_std

#print axioms app_std_congr
#print axioms app_cut_congr
#print axioms namedStd_congr
#print axioms namedCut_congr
#print axioms tuple2
#print axioms formed_same
#print axioms legacy_sentence
#print axioms realize_empty
#print axioms realize_two
#print axioms formedSource_realization
#print axioms formedSource_std
#print axioms formedSource_cut_false
#print axioms formedSource_independent
end
end ATG.GrammarVPVAllFormedNamed
