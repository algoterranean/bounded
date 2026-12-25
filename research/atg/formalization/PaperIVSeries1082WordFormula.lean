import PaperIVSeries1082WordOps
namespace ATG.PaperIVSeries1082.Word
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
set_option linter.unusedSimpArgs false
-- Canonical bit rows in a string, stride k+1 includes the carry-out cell.
def readRow (k r : Nat) (W : List Bool) (i : Nat) : Bool :=
  W.getD (r*(k+1)+i) false

def bitF (k r i : E) : P := bit (add (mul r (succ k)) i) 0
def xorF (a b : P) : P := or (and a (not b)) (and (not a) b)
def xor3F (a b c : P) : P := xorF (xorF a b) c
def majF (a b c : P) : P := or (or (and a b) (and a c)) (and b c)

def addRowsF (k x y z c : E) : P :=
  and (not (bitF k c zero))
    (and (not (bitF k c k))
      (all k fun i => imp (lt i k)
        (and (iff (bitF k z i) (xor3F (bitF k x i) (bitF k y i) (bitF k c i)))
          (iff (bitF k c (succ i)) (majF (bitF k x i) (bitF k y i) (bitF k c i))))))

def lessRowsF (k x y : E) : P :=
  existsN k fun i => and (lt i k)
    (and (not (bitF k x i))
      (and (bitF k y i)
        (all k fun j => imp (and (lt j k) (lt i j)) (iff (bitF k x j) (bitF k y j)))))

def equalRowsF (k x y : E) : P :=
  all k fun i => imp (lt i k) (iff (bitF k x i) (bitF k y i))

def addFormula : Formula := addRowsF (free 0) (free 1) (free 2) (free 3) (free 4) 0
def lessFormula : Formula := lessRowsF (free 0) (free 1) (free 2) 0
def equalFormula : Formula := equalRowsF (free 0) (free 1) (free 2) 0

def numEnv (k x y z c : Nat) : NEnv listModel :=
  fun i=> if i=0 then k else if i=1 then x else if i=2 then y else if i=3 then z else c

theorem bool_eq_iff (a b : Bool) : (a=true ↔ b=true) ↔ a=b := by cases a <;> cases b <;> simp

theorem xor_iff (a b : Bool) :
    ((a=true ∧ ¬ b=true) ∨ (¬ a=true ∧ b=true)) ↔ Bool.xor a b=true := by
  cases a <;> cases b <;> decide

theorem maj_iff (a b c : Bool) :
    (((a=true ∧ b=true) ∨ (a=true ∧ c=true)) ∨ (b=true ∧ c=true)) ↔ maj a b c=true := by
  cases a <;> cases b <;> cases c <;> decide

theorem add_formula_exact (k x y z c : Nat) (W : List Bool) :
    Eval listModel (numEnv k x y z c) (fun _=>W) addFormula ↔
      readRow k c W 0=false ∧ readRow k c W k=false ∧
      AddLocal k (readRow k x W) (readRow k y W) (readRow k z W) (readRow k c W) := by
  simp only [addFormula,addRowsF,bitF,xor3F,xorF,majF,
    iff,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,bit,lt,eq,free,succ,zero,one,mul,add,all,Eval,evalTerm,
    numEnv,listModel,push,readRow,AddLocal]
  simp only [show 1≠0 by decide,show 2≠0 by decide,show 3≠0 by decide,show 4≠0 by decide,
    show 2≠1 by decide,show 3≠1 by decide,show 4≠1 by decide,show 3≠2 by decide,show 4≠2 by decide,show 4≠3 by decide,
    if_true,if_false,Nat.reduceAdd,sub_self,Nat.succ_eq_add_one]
  -- Convert the Boolean truth tables using their checked ordinary equivalences.
  simp [Bool.not_eq_true,← iff_iff_implies_and_implies,xor_iff,maj_iff,bool_eq_iff,xor3]
  intro hc0 hck
  constructor
  · intro h i hi
    obtain ⟨hbit,hcarry⟩ := h i hi.le hi.ne
    refine ⟨?_,hcarry⟩
    generalize W[x*(k+1)+i]?.getD false = a at hbit ⊢
    generalize W[y*(k+1)+i]?.getD false = b at hbit ⊢
    generalize W[c*(k+1)+i]?.getD false = d at hbit ⊢
    generalize W[z*(k+1)+i]?.getD false = e at hbit ⊢
    cases a <;> cases b <;> cases d <;> cases e <;> simp at hbit ⊢ <;> assumption
  · intro h i hi hne
    obtain ⟨hbit,hcarry⟩ := h i (by omega)
    refine ⟨?_,hcarry⟩
    generalize W[x*(k+1)+i]?.getD false = a at hbit ⊢
    generalize W[y*(k+1)+i]?.getD false = b at hbit ⊢
    generalize W[c*(k+1)+i]?.getD false = d at hbit ⊢
    generalize W[z*(k+1)+i]?.getD false = e at hbit ⊢
    cases a <;> cases b <;> cases d <;> cases e <;> simp at hbit ⊢ <;> assumption

theorem less_formula_exact (k x y : Nat) (W : List Bool) :
    Eval listModel (numEnv k x y 0 0) (fun _=>W) lessFormula ↔
      LessLocal k (readRow k x W) (readRow k y W) := by
  simp [lessFormula,lessRowsF,bitF,iff,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,bit,lt,eq,free,succ,zero,one,mul,add,
    all,existsN,Eval,evalTerm,numEnv,listModel,push,readRow,LessLocal,← iff_iff_implies_and_implies,bool_eq_iff]
  constructor
  · rintro ⟨i,hik,hine,hx,hy,higher⟩
    refine ⟨i,by omega,hx,hy,?_⟩
    intro j hj hij
    exact higher j (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨i,hi,hx,hy,higher⟩
    refine ⟨i,by omega,by omega,hx,hy,?_⟩
    intro j _ hj hji hne
    exact higher j (by omega) (by omega)

theorem equal_formula_exact (k x y : Nat) (W : List Bool) :
    Eval listModel (numEnv k x y 0 0) (fun _=>W) equalFormula ↔
      ∀ i<k,readRow k x W i=readRow k y W i := by
  simp [equalFormula,equalRowsF,bitF,iff,imp,PaperI.NativeFormula.and,bit,lt,eq,free,succ,one,mul,add,
    all,Eval,evalTerm,numEnv,listModel,push,readRow,← iff_iff_implies_and_implies,bool_eq_iff]
  constructor
  · intro h i hi
    exact h i hi.le hi.ne
  · intro h i _ hi
    apply h
    omega

#print axioms bool_eq_iff
#print axioms xor_iff
#print axioms maj_iff
#print axioms add_formula_exact
#print axioms less_formula_exact
#print axioms equal_formula_exact
end ATG.PaperIVSeries1082.Word
