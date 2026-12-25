import GrammarCYKCost
import Mathlib.ModelTheory.Complexity

/-! Actual tagged standard universe and its polynomial-output universal
function expansion. The language admits all polynomial-measure bounded
operations, so in particular every actual fixed FP operation of the
unary-number/canonical-string presentation. It is not identified with
single-sorted PV1. -/
namespace ATG.GrammarNamedModel
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarCut ATG.PowerGrammarHorizon ATG.GrammarRecords
open ATG.GrammarCYKAlgorithm
noncomputable section

abbrev Val := Nat ⊕ {s : List Bool // Canon s}
def measure : Val→Nat
  | .inl x=>x
  | .inr s=>s.val.length

structure POp (k : Nat) where
  run : (Fin k→Val)→Val
  exponent : Nat
  bound : ∀ x, measure (run x)≤(2+∑ j,measure (x j))^exponent

def Lang : Language := ⟨POp,fun _=>Empty⟩

instance stdStructure : Lang.Structure Val where
  funMap f x := f.run x
  RelMap r _ := Empty.elim r

instance : Nonempty Val := ⟨.inl 0⟩

def VM := (U : Filter Nat).Product (fun _ : Nat=>Val)
instance : Lang.Structure VM := FirstOrder.Language.Ultraproduct.structure
instance : Nonempty VM := ⟨((fun _ : Nat=>(Sum.inl 0 : Val)) : (U : Filter Nat).Product (fun _ : Nat=>Val))⟩

def vSeq (f : Nat→Val) : VM := (f : (U : Filter Nat).Product (fun _ : Nat=>Val))
def vStd (v : Val) : VM := vSeq (fun _=>v)

def measureU (x : VM) : M :=
  Quotient.liftOn x (fun f=>ofSeq (fun i=>measure (f i))) (by
    intro f g h
    apply Quotient.sound
    exact h.mono (fun i hi=>congrArg measure hi))

def Small (x : VM) : Prop := Poly (measureU x)

theorem poly_fin_sum {k : Nat} (f : Fin k→Nat→Nat)
    (h : ∀ j,Poly (ofSeq (f j))) :
    Poly (ofSeq (fun i=>∑ j,f j i)) := by
  classical
  have hs (s : Finset (Fin k)) : Poly (ofSeq (fun i=>∑ j∈s,f j i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using std_poly 0
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact poly_add_seq _ _ (h j) ih
  exact hs Finset.univ

theorem poly_power (f : Nat→Nat) (h : Poly (ofSeq f)) (k : Nat) :
    Poly (ofSeq (fun i=>f i^k)) := by
  induction k with
  | zero => simpa using std_poly 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact poly_mul_seq _ _ ih h

theorem funMap_seq {k : Nat} (f : POp k) (x : Fin k→Nat→Val) :
    funMap (L:=Lang) f (fun j=>vSeq (x j))=vSeq (fun i=>f.run (fun j=>x j i)) :=
  FirstOrder.Language.Ultraproduct.funMap_cast (L:=Lang) f x

theorem small_funMap {k : Nat} (f : POp k) (x : Fin k→VM)
    (hx : ∀ j,Small (x j)) : Small (funMap (L:=Lang) f x) := by
  classical
  let r : Fin k→Nat→Val := fun j=>Classical.choose (Quotient.exists_rep (x j))
  have hr (j : Fin k) : vSeq (r j)=x j := Classical.choose_spec (Quotient.exists_rep (x j))
  have hx' : x=(fun j=>vSeq (r j)) := funext fun j=>(hr j).symm
  rw [hx',funMap_seq]
  have hpoly (j : Fin k) : Poly (ofSeq fun i=>measure (r j i)) := by
    have h := hx j
    rw [← hr j] at h
    exact h
  have hs := poly_fin_sum (fun j i=>measure (r j i)) hpoly
  have hb := poly_add_seq (fun _=>2) _ (std_poly 2) hs
  have hp := poly_power _ hb f.exponent
  change Poly (ofSeq fun i=>measure (f.run (fun j=>r j i)))
  exact poly_initial hp ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>f.bound _))

/-- True actual universal function axioms descend to this genuine
substructure, by Mathlib's universal sentence transfer. -/
def Cut : Lang.Substructure VM where
  carrier := {v | Small v}
  fun_mem := fun f x hx=>small_funMap f x hx

def diagonal : Val ↪ₑ[Lang] VM where
  toFun := vStd
  map_formula' {n} φ x := by
    change φ.Realize (fun i=>((fun _ : Nat=>x i) :
      (U : Filter Nat).Product (fun _ : Nat=>Val))) ↔ φ.Realize x
    rw [FirstOrder.Language.Ultraproduct.realize_formula_cast]
    simp

def UT : Lang.Theory := {φ | φ.IsUniversal ∧ Val ⊨ φ}

instance : UT.IsUniversal := ⟨fun _ h => h.1⟩

instance std_models_UT : Val ⊨ UT where
  realize_of_mem := fun φ h=>h.2

instance ambient_models_UT : VM ⊨ UT where
  realize_of_mem := fun φ h=>(diagonal.map_sentence φ).mp h.2

theorem cut_models_UT : Cut ⊨ UT := inferInstance

def boolVal (b : Bool) : Val := .inl (if b then 1 else 0)
theorem boolVal_measure (b : Bool) : measure (boolVal b)≤1 := by cases b <;> decide

def validRun (v : Val) : Bool :=
  match v with | .inl _=>false | .inr G=>(decodeGrammar G.val).isSome

def markedRun (v : Val) : Bool :=
  match v with | .inl _=>false | .inr F=>decide (0<F.val.length)

def cykRun (x y : Val) : Bool :=
  match x,y with
  | .inr G,.inr F=>cykMember G.val F.val (F.val.length-1)
  | _,_=>false

def p2Run (v : Val) : Bool :=
  match v with | .inl _=>false | .inr F=>power2Raw F.val (F.val.length-1)

def unaryBool (f : Val→Bool) : POp 1 where
  run x := boolVal (f (x 0))
  exponent := 1
  bound x := by have h:=boolVal_measure (f (x 0)); simp; omega

def binaryBool (f : Val→Val→Bool) : POp 2 where
  run x := boolVal (f (x 0) (x 1))
  exponent := 1
  bound x := by have h:=boolVal_measure (f (x 0) (x 1)); simp; omega

def validOp := unaryBool validRun
def markedOp := unaryBool markedRun
def cykOp := binaryBool cykRun
def powOp := unaryBool p2Run

def oneOp : POp 0 where
  run _ := .inl 1
  exponent := 1
  bound _ := by simp [measure]

def apply1 (f : POp 1) (t : VM) : VM := funMap (L:=Lang) f ![t]
def apply2 (f : POp 2) (u v : VM) : VM := funMap (L:=Lang) f ![u,v]
def oneU : VM := vStd (.inl 1)

theorem apply1_seq (f : POp 1) (x : Nat→Val) :
    apply1 f (vSeq x)=vSeq (fun i=>f.run ![x i]) := by
  unfold apply1
  have he : ![vSeq x]=(fun j : Fin 1=>vSeq (![x] j)) := by
    funext j
    have hj : j=0 := by omega
    subst j; rfl
  rw [he,funMap_seq]
  congr 1
  funext i
  congr 1
  funext j
  have hj : j=0 := by omega
  subst j; rfl

theorem apply2_seq (f : POp 2) (x y : Nat→Val) :
    apply2 f (vSeq x) (vSeq y)=vSeq (fun i=>f.run ![x i,y i]) := by
  unfold apply2
  have he : ![vSeq x,vSeq y]=(fun j : Fin 2=>vSeq (![x,y] j)) := by
    funext j
    have hj : j=0 ∨ j=1 := by
      have h : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
      exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
    rcases hj with rfl|rfl <;> rfl
  rw [he,funMap_seq]
  congr 1
  funext i
  congr 1
  funext j
  have hj : j=0 ∨ j=1 := by
    have h : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
  rcases hj with rfl|rfl <;> rfl

#print axioms poly_fin_sum
#print axioms poly_power
#print axioms funMap_seq
#print axioms small_funMap
#print axioms cut_models_UT
#print axioms boolVal_measure
#print axioms apply1_seq
#print axioms apply2_seq
end
end ATG.GrammarNamedModel
