import GrammarVPVSchemes

/-! Literal sorted syntax for universal theory and closed named sentence.
The universal prefix uses an arbitrary finite typed context; unrestricted
quantifiers use actual dependent environments, not guarded tags. -/
namespace ATG.GrammarVPVLanguage
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
noncomputable section

def cextend {k : Nat} {arg : Fin k→Ty} (s : Ty) (y : CutCar s)
    (x : (j : Fin k)→CutCar (arg j)) :
    (j : Fin (k+1))→CutCar (Fin.cases s arg j) :=
  fun j=>by
    refine Fin.cases (motive:=fun j=>CutCar (Fin.cases s arg j)) ?_ ?_ j
    · exact y
    · intro i; exact x i

def extendSort {k : Nat} {arg : Fin k→Ty} (s : Ty) (y : Car s) (x : Env arg) :
    Env (Fin.cases s arg) :=
  fun j=>Fin.cases (motive:=fun j=>Car (Fin.cases s arg j)) y x j

def Matrix.neg {n : Nat} {ctx : Fin n→Ty} (a : Matrix ctx) : Matrix ctx := .impl a .falsum
def Matrix.conj {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) : Matrix ctx :=
  Matrix.neg (.impl a (Matrix.neg b))
def Matrix.disj {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) : Matrix ctx :=
  .impl (Matrix.neg a) b
def Matrix.iff {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) : Matrix ctx :=
  Matrix.conj (.impl a b) (.impl b a)

theorem eval_conj {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) (x : Env ctx) :
    satisfies x (Matrix.conj a b) ↔ satisfies x a ∧ satisfies x b := by
  unfold Matrix.conj Matrix.neg
  simp only [satisfies]; tauto

theorem eval_disj {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) (x : Env ctx) :
    satisfies x (Matrix.disj a b) ↔ satisfies x a ∨ satisfies x b := by
  unfold Matrix.disj Matrix.neg
  simp only [satisfies]; tauto

theorem eval_iff {n : Nat} {ctx : Fin n→Ty} (a b : Matrix ctx) (x : Env ctx) :
    satisfies x (Matrix.iff a b) ↔ (satisfies x a ↔ satisfies x b) := by
  unfold Matrix.iff
  rw [eval_conj]
  simp only [satisfies]; tauto

inductive Formula : {k : Nat}→(Fin k→Ty)→Type where
  | mat {k : Nat} {arg : Fin k→Ty} (p : Matrix arg) : Formula arg
  | impl {k : Nat} {arg : Fin k→Ty} (a b : Formula arg) : Formula arg
  | all {k : Nat} {arg : Fin k→Ty} (s : Ty) (body : Formula (Fin.cases s arg)) : Formula arg

def Formula.neg {k : Nat} {arg : Fin k→Ty} (a : Formula arg) : Formula arg :=
  .impl a (.mat .falsum)
def Formula.conj {k : Nat} {arg : Fin k→Ty} (a b : Formula arg) : Formula arg :=
  Formula.neg (.impl a (Formula.neg b))
def Formula.ex {k : Nat} {arg : Fin k→Ty} (s : Ty) (a : Formula (Fin.cases s arg)) : Formula arg :=
  Formula.neg (.all s (Formula.neg a))

def truth : {k : Nat}→{arg : Fin k→Ty}→Env arg→Formula arg→Prop
  | _,_,x,.mat p => satisfies x p
  | _,_,x,.impl a b => truth x a→truth x b
  | _,_,x,.all s b => ∀ y : Car s,truth (extendSort s y x) b

def ctruth : {k : Nat}→{arg : Fin k→Ty}→((j : Fin k)→CutCar (arg j))→Formula arg→Prop
  | _,_,x,.mat p => csatisfies x p
  | _,_,x,.impl a b => ctruth x a→ctruth x b
  | _,_,x,.all s b => ∀ y : CutCar s,ctruth (cextend s y x) b

theorem truth_conj {k : Nat} {arg : Fin k→Ty} (x : Env arg) (a b : Formula arg) :
    truth x (Formula.conj a b) ↔ truth x a ∧ truth x b := by
  simp only [Formula.conj,Formula.neg,truth,satisfies]; tauto

theorem ctruth_conj {k : Nat} {arg : Fin k→Ty} (x : (j : Fin k)→CutCar (arg j)) (a b : Formula arg) :
    ctruth x (Formula.conj a b) ↔ ctruth x a ∧ ctruth x b := by
  simp only [Formula.conj,Formula.neg,ctruth,csatisfies]; tauto

theorem truth_ex {k : Nat} {arg : Fin k→Ty} (x : Env arg) (s : Ty)
    (a : Formula (Fin.cases s arg)) :
    truth x (Formula.ex s a) ↔ ∃ y : Car s,truth (extendSort s y x) a := by
  simp only [Formula.ex,Formula.neg,truth,satisfies]
  exact not_forall_not

theorem ctruth_ex {k : Nat} {arg : Fin k→Ty} (x : (j : Fin k)→CutCar (arg j)) (s : Ty)
    (a : Formula (Fin.cases s arg)) :
    ctruth x (Formula.ex s a) ↔ ∃ y : CutCar s,ctruth (cextend s y x) a := by
  simp only [Formula.ex,Formula.neg,ctruth,csatisfies]
  exact not_forall_not

abbrev EmptyCtx : Fin 0→Ty := Fin.elim0
abbrev OneStr : Fin 1→Ty := Fin.cases Ty.str EmptyCtx
abbrev TwoStr : Fin 2→Ty := Fin.cases Ty.str OneStr

def oneT {k : Nat} {ctx : Fin k→Ty} : Term ctx Ty.num := .app one Fin.elim0
def validG : Matrix OneStr := .equal (.app valid (fun _=>.var 0)) oneT
def markedF : Matrix TwoStr := .equal (.app marked (fun _=>.var 0)) oneT
def agreeGF : Matrix TwoStr :=
  .equal (.app cyk ![.var 1,.var 0]) (.app p2 (fun _=>.var 0))
def N_term : Formula EmptyCtx :=
  Formula.neg (Formula.ex Ty.str (Formula.conj (.mat validG)
    (.all Ty.str (.mat (.impl markedF agreeGF)))))

theorem N_term_std : truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term ↔ ¬TotalStd := by
  unfold N_term
  change (¬truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _)) ↔ _
  rw [truth_ex]
  apply not_congr
  apply exists_congr
  intro G
  rw [truth_conj]
  change _ ↔ valid.run ![G]=1 ∧ _
  apply and_congr
  · rfl
  · change (∀ F : Str, _) ↔ _
    apply forall_congr'
    intro F
    rfl

theorem N_term_cut : ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term ↔ ¬TotalCut := by
  unfold N_term
  change (¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) (Formula.ex Ty.str _)) ↔ _
  rw [ctruth_ex]
  apply not_congr
  apply exists_congr
  intro G
  rw [ctruth_conj]
  apply and_congr
  · rfl
  · change (∀ F : CStr, _) ↔ _
    apply forall_congr'
    intro F
    rfl

/-- An actual universally closed finite sorted open matrix. -/
structure Universal where
  k : Nat
  ctx : Fin k→Ty
  matrix : Matrix ctx

def TrueStd (a : Universal) : Prop := ∀ x,satisfies x a.matrix
def TrueCut (a : Universal) : Prop := ∀ x,csatisfies x a.matrix
def TrueUniversal : Set Universal := {a | TrueStd a}

theorem true_universal_cut (a : Universal) (h : a∈TrueUniversal) : TrueCut a :=
  universal_transfer a.matrix h

def ModelsStd (T : Set Universal) : Prop := ∀ a∈T,TrueStd a
def ModelsCut (T : Set Universal) : Prop := ∀ a∈T,TrueCut a

theorem sorted_independence (T : Set Universal) (h : ModelsStd T) :
    ModelsStd T ∧ ModelsCut T ∧ truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term ∧ ¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term := by
  refine ⟨h,?_,N_term_std.mpr std_false,?_⟩
  · intro a ha; exact true_universal_cut a (h a ha)
  · exact fun h=> (N_term_cut.mp h) cut_true

#print axioms eval_conj
#print axioms eval_disj
#print axioms eval_iff
#print axioms truth_conj
#print axioms ctruth_conj
#print axioms truth_ex
#print axioms ctruth_ex
#print axioms N_term_std
#print axioms N_term_cut
#print axioms true_universal_cut
#print axioms sorted_independence
end
end ATG.GrammarVPVLanguage
