import CoordinateSelector
import BoundedCanonicalTransfer
import BoundedCircuitComposition
import PaperIIIModTheory
import PowerGrammarHorizon
import Mathlib.Tactic.DeriveEncodable

/-! Countable literal program grammar for the actual restricted coordinate
hull. Every standard execution uses deterministic bounded least selection,
canonical bit comprehension, unary arithmetic, and fixed-modulus prefix.
This is not a grammar of arbitrary circuit families. -/
namespace ATG.CoordinateResourcePrograms
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.BoundedSelectorEval ATG.BoundedFormulaCircuit
open ATGPaperIIIModSyntax ATGPaperIIIModTheory
noncomputable section

inductive Program where
  | base | input | empty | zero | one
  | add : Program→Program→Program
  | mul : Program→Program→Program
  | len : Program→Program
  | nilN | nilS
  | consN : Program→Program→Program
  | consS : Program→Program→Program
  | select : NTerm→Formula→Program→Program→Program
  | comp : Formula→Program→Program→Program→Program
  | primePrefix : Program→Program→Program

deriving instance Encodable for NTerm
deriving instance Encodable for Formula
deriving instance Encodable for Program

inductive Value where
  | num : Nat→Value
  | str : List Bool→Value
  | nums : List Nat→Value
  | strs : List (List Bool)→Value

def getN : Value→Nat | .num a=>a | _=>0
def getS : Value→List Bool | .str a=>a | _=>[]
def getNS : Value→List Nat | .nums a=>a | _=>[]
def getSS : Value→List (List Bool) | .strs a=>a | _=>[]
def numEnv (v : Value) : Nat→Nat := fun i=>(getNS v).getD i 0
def strEnv (v : Value) : Nat→List Bool := fun i=>(getSS v).getD i []

def concretePrefix (m r : Nat) (X : List Bool) (hm : 0<m) :
    ATGPaperIIITrace.Prefix m r (inputBits X r) where
  row i := ⟨residueValue m X i.val,by
    cases i.val with
    | zero => exact hm
    | succ i => exact Nat.mod_lt _ hm⟩
  init := rfl
  update _ := rfl

def primeWord (m r : Nat) (X : List Bool) : List Bool :=
  if hm : 0<m then rowWord (concretePrefix m r X hm) else []

theorem primeWord_canon (m r : Nat) (X : List Bool) : Canon (primeWord m r X) := by
  unfold primeWord
  split
  · exact rowWord_canon _
  · exact Or.inl rfl

theorem primeWord_length_le (m r : Nat) (X : List Bool) :
    (primeWord m r X).length≤(r+1)*m+1 := by
  unfold primeWord
  split
  · exact le_of_eq (rowWord_shape _)
  · simp

theorem primeWord_correct (m r : Nat) (X : List Bool) (hm : 0<m) :
    Eval stdModel (fun _=>r) (fun j=>if j=0 then X else primeWord m r X) (modFormula m) := by
  unfold primeWord
  rw [dif_pos hm]
  exact prefix_formula hm (concretePrefix m r X hm)

/-- Actual standard execution. Numeric variables use literal arithmetic;
no ambient choice is used for selection or comprehension. -/
def run (m n : Nat) (X : List Bool) : Program→Value
  | .base => .num (n+2)
  | .input => .str (trim X)
  | .empty => .str []
  | .zero => .num 0
  | .one => .num 1
  | .add a b => .num (getN (run m n X a)+getN (run m n X b))
  | .mul a b => .num (getN (run m n X a)*getN (run m n X b))
  | .len a => .num (getS (run m n X a)).length
  | .nilN => .nums []
  | .nilS => .strs []
  | .consN a b => .nums (getN (run m n X a)::getNS (run m n X b))
  | .consS a b => .strs (getS (run m n X a)::getSS (run m n X b))
  | .select t p a b => .num (BoundedSelectorEval.select t p
      (numEnv (run m n X a)) (strEnv (run m n X b)))
  | .comp p a b c => .str (trim (BoundedSelectorEval.comp p
      (numEnv (run m n X a)) (strEnv (run m n X b)) (getN (run m n X c))))
  | .primePrefix a b => .str (primeWord m (getN (run m n X a)) (getS (run m n X b)))

def Bound (B : Nat) : Value→Prop
  | .num a=>a≤B
  | .str a=>Canon a ∧ a.length≤B
  | .nums a=>∀ x∈a,x≤B
  | .strs a=>∀ x∈a,Canon x ∧ x.length≤B

theorem bound_mono {A B : Nat} {v : Value} (ha : Bound A v) (h : A≤B) : Bound B v := by
  cases v with
  | num a => exact ha.trans h
  | str a => exact ⟨ha.1,ha.2.trans h⟩
  | nums a => exact fun x hx=>(ha x hx).trans h
  | strs a => exact fun x hx=>⟨(ha x hx).1,(ha x hx).2.trans h⟩

theorem bound_getN {B : Nat} {v : Value} (h : Bound B v) : getN v≤B := by
  cases v <;> simp_all [getN,Bound]
theorem bound_getS {B : Nat} {v : Value} (h : Bound B v) :
    Canon (getS v) ∧ (getS v).length≤B := by
  cases v <;> simp_all [getS,Bound,Canon]
theorem bound_getNS {B : Nat} {v : Value} (h : Bound B v) :
    ∀ x∈getNS v,x≤B := by
  cases v <;> simp_all [getNS,Bound]
theorem bound_getSS {B : Nat} {v : Value} (h : Bound B v) :
    ∀ x∈getSS v,Canon x ∧ x.length≤B := by
  cases v <;> simp_all [getSS,Bound]
theorem bound_numEnv {B : Nat} {v : Value} (h : Bound B v) (i : Nat) :
    numEnv v i≤B := by
  unfold numEnv
  by_cases hi : i<(getNS v).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact bound_getNS h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
    omega
theorem bound_strEnv {B : Nat} {v : Value} (h : Bound B v) (i : Nat) :
    Canon (strEnv v i) ∧ (strEnv v i).length≤B := by
  unfold strEnv
  by_cases hi : i<(getSS v).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact bound_getSS h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
    simp [Canon]

def budget (m n : Nat) : Program→Nat
  | .base | .input => n+2
  | .empty | .zero | .one | .nilN | .nilS => 1
  | .add a b | .consN a b | .consS a b => budget m n a + budget m n b
  | .mul a b => budget m n a*budget m n b
  | .len a => budget m n a
  | .select t p a b => termBound (budget m n a + budget m n b) t
  | .comp p a b c => budget m n c
  | .primePrefix a b => (budget m n a+1)*m+1

theorem run_bound (m n : Nat) (X : List Bool) (hx : X.length≤n+2) (t : Program) :
    Bound (budget m n t) (run m n X t) := by
  induction t with
  | base => simp [budget,run,Bound]
  | input => exact ⟨trim_canon _,(trim_length X).trans hx⟩
  | empty | zero | one | nilN | nilS => simp [budget,run,Bound,Canon]
  | add a b ha hb => exact Nat.add_le_add (bound_getN ha) (bound_getN hb)
  | mul a b ha hb => exact Nat.mul_le_mul (bound_getN ha) (bound_getN hb)
  | len a ha => exact (bound_getS ha).2
  | consN a b ha hb =>
    change ∀ x∈getN (run m n X a)::getNS (run m n X b),x≤budget m n a+budget m n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (bound_getN ha).trans (by simp)
    · exact (bound_getNS hb _ hx).trans (by omega)
  | consS a b ha hb =>
    change ∀ x∈getS (run m n X a)::getSS (run m n X b),Canon x ∧ x.length≤budget m n a+budget m n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨(bound_getS ha).1,(bound_getS ha).2.trans (by simp)⟩
    · exact ⟨(bound_getSS hb _ hx).1,(bound_getSS hb _ hx).2.trans (by omega)⟩
  | select t p a b ha hb =>
    change BoundedSelectorEval.select t p _ _≤_
    apply (select_fits t p _ _).trans
    rw [←tv_correct]
    apply tv_bound
    · intro i
      exact (bound_numEnv ha i).trans (by simp)
    · intro i
      exact (bound_strEnv hb i).2.trans (by omega)
  | comp p a b c ha hb hc =>
    refine ⟨trim_canon _,(trim_length _).trans ?_⟩
    rw [comp_length]
    exact bound_getN hc
  | primePrefix a b ha hb =>
    refine ⟨primeWord_canon _ _ _,(primeWord_length_le _ _ _).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.add_le_add_right (bound_getN ha) 1)) 1

/-- Uniform polynomial magnitude over *all* standard input words of size
at most n+2. This controls unary one-hot numeric tags as well as strings. -/
def Growth (f : Nat→Nat) : Prop := ∃ e,∀ n,f n≤(n+2)^e

theorem growth_const (c : Nat) : Growth (fun _=>c) := by
  refine ⟨c,fun n=>?_⟩
  exact (ATG.PowerGrammarHorizon.self_le_two_pow c).trans (Nat.pow_le_pow_left (by omega) _)

theorem growth_base : Growth (fun n=>n+2) := ⟨1,fun i=>by simp⟩

theorem growth_add {f g : Nat→Nat} (hf : Growth f) (hg : Growth g) :
    Growth (fun n=>f n+g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun n=>?_⟩
  have h1 := (ha n).trans (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_max_left a b))
  have h2 := (hb n).trans (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_max_right a b))
  rw [pow_succ]
  calc
    f n+g n≤(n+2)^max a b+(n+2)^max a b := Nat.add_le_add h1 h2
    _ = (n+2)^max a b*2 := by omega
    _ ≤ (n+2)^max a b*(n+2) := Nat.mul_le_mul_left _ (by omega)

theorem growth_mul {f g : Nat→Nat} (hf : Growth f) (hg : Growth g) :
    Growth (fun n=>f n*g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun n=>?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem termBound_growth {f : Nat→Nat} (hf : Growth f) (t : NTerm) :
    Growth (fun n=>termBound (f n) t) := by
  induction t with
  | var | length => exact hf
  | zero => exact growth_const 0
  | one => exact growth_const 1
  | add a b ha hb => exact growth_add ha hb
  | mul a b ha hb => exact growth_mul ha hb

theorem budget_growth (m : Nat) (t : Program) : Growth (fun n=>budget m n t) := by
  induction t with
  | base | input => exact growth_base
  | empty | zero | one | nilN | nilS => exact growth_const 1
  | add a b ha hb | consN a b ha hb | consS a b ha hb => exact growth_add ha hb
  | mul a b ha hb => exact growth_mul ha hb
  | len a ha => exact ha
  | select t p a b ha hb => exact termBound_growth (growth_add ha hb) t
  | comp p a b c ha hb hc => exact hc
  | primePrefix a b ha hb => exact growth_add (growth_mul (growth_add ha (growth_const 1)) (growth_const m)) (growth_const 1)

theorem run_polynomial (m : Nat) (t : Program) :
    ∃ e, ∀ n X, X.length≤n+2 → Bound ((n+2)^e) (run m n X t) := by
  obtain ⟨e,he⟩ := budget_growth m t
  exact ⟨e,fun n X h=>bound_mono (run_bound m n X h t) (he n)⟩

#print axioms primeWord_canon
#print axioms primeWord_length_le
#print axioms primeWord_correct
#print axioms bound_mono
#print axioms bound_getN
#print axioms bound_getS
#print axioms bound_getNS
#print axioms bound_getSS
#print axioms bound_numEnv
#print axioms bound_strEnv
#print axioms growth_const
#print axioms growth_base
#print axioms growth_add
#print axioms growth_mul
#print axioms termBound_growth
#print axioms run_bound
#print axioms budget_growth
#print axioms run_polynomial
end
end ATG.CoordinateResourcePrograms
