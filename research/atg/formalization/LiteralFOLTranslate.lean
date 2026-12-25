import GuardedClosedShift
import Mathlib.ModelTheory.Semantics

/-! Exact translation of the old two-sorted bounded and full syntax
into conventional Mathlib one-sort FOL with explicit sort predicates.
The later semantic proof uses the actual terms and guarded quantifiers. -/
namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula FirstOrder FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

inductive Func : Nat→Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2
  | len : Func 1

inductive Rel : Nat→Type
  | num : Rel 1
  | str : Rel 1
  | le : Rel 2
  | bit : Rel 2

def lang : Language := ⟨Func,Rel⟩

abbrev MT (α : Type) (n : Nat) := lang.Term (α⊕Fin n)
abbrev MF (α : Type) (n : Nat) := lang.BoundedFormula α n
abbrev Maps (α : Type) (n : Nat) := Nat→MT α n

def constTerm {α : Type} {n : Nat} (f : Func 0) : MT α n :=
  .func f Fin.elim0

def addTerm {α : Type} {n : Nat} (a b : MT α n) : MT α n := .func Func.add ![a,b]
def mulTerm {α : Type} {n : Nat} (a b : MT α n) : MT α n := .func Func.mul ![a,b]
def lenTerm {α : Type} {n : Nat} (a : MT α n) : MT α n := .func Func.len ![a]

def relOne {α : Type} {n : Nat} (r : Rel 1) (t : MT α n) : MF α n := .rel r ![t]
def relTwo {α : Type} {n : Nat} (r : Rel 2) (a b : MT α n) : MF α n := .rel r ![a,b]

def termTrans {α : Type} {n : Nat} (N S : Maps α n) : NTerm→MT α n
  | .var j=>N j
  | .zero=>constTerm Func.zero
  | .one=>constTerm Func.one
  | .add a b=>addTerm (termTrans N S a) (termTrans N S b)
  | .mul a b=>mulTerm (termTrans N S a) (termTrans N S b)
  | .length j=>lenTerm (S j)

def liftTerm {α : Type} {n : Nat} (t : MT α n) : MT α (n+1) :=
  t.relabel (Sum.map id Fin.castSucc)
def liftMap {α : Type} {n : Nat} (N : Maps α n) : Maps α (n+1) := fun j=>liftTerm (N j)
def lastTerm {α : Type} {n : Nat} : MT α (n+1) := .var (.inr (Fin.last n))
def pushMap {α : Type} {n : Nat} (N : Maps α n) : Maps α (n+1) :=
  push lastTerm (liftMap N)

def boundTrans {α : Type} : (p : ATG.TwoSorted.Formula) → {n : Nat} → Maps α n → Maps α n → MF α n
  | .falsum,_,_,_=>⊥
  | .truth,_,_,_=>⊤
  | .eq a b,_,N,S=>.equal (termTrans N S a) (termTrans N S b)
  | .strEq i j,_,_,S=>.equal (S i) (S j)
  | .le a b,_,N,S=>relTwo Rel.le (termTrans N S a) (termTrans N S b)
  | .bit a j,_,N,S=>relTwo Rel.bit (termTrans N S a) (S j)
  | .not p,_,N,S=>(boundTrans p N S).not
  | .and p q,_,N,S=>boundTrans p N S ⊓ boundTrans q N S
  | .or p q,_,N,S=>boundTrans p N S ⊔ boundTrans q N S
  | .implies p q,_,N,S=>(boundTrans p N S).imp (boundTrans q N S)
  | .allLE t p,_,N,S=>
    .all ((relOne Rel.num lastTerm ⊓ relTwo Rel.le lastTerm (liftTerm (termTrans N S t))).imp
      (boundTrans p (pushMap N) (liftMap S)))
  | .someLE t p,_,N,S=>
    ((relOne Rel.num lastTerm ⊓ relTwo Rel.le lastTerm (liftTerm (termTrans N S t))) ⊓
      boundTrans p (pushMap N) (liftMap S)).ex

def fullTrans {α : Type} : (p : FullFormula)→{n : Nat}→Maps α n→Maps α n→MF α n
  | .bounded p,_,N,S=>boundTrans p N S
  | .falsum,_,_,_=>⊥
  | .truth,_,_,_=>⊤
  | .not p,_,N,S=>(fullTrans p N S).not
  | .and p q,_,N,S=>fullTrans p N S ⊓ fullTrans q N S
  | .or p q,_,N,S=>fullTrans p N S ⊔ fullTrans q N S
  | .implies p q,_,N,S=>(fullTrans p N S).imp (fullTrans q N S)
  | .allN p,_,N,S=>.all ((relOne Rel.num lastTerm).imp (fullTrans p (pushMap N) (liftMap S)))
  | .someN p,_,N,S=>((relOne Rel.num lastTerm) ⊓ fullTrans p (pushMap N) (liftMap S)).ex
  | .allS p,_,N,S=>.all ((relOne Rel.str lastTerm).imp (fullTrans p (liftMap N) (pushMap S)))
  | .someS p,_,N,S=>((relOne Rel.str lastTerm) ⊓ fullTrans p (liftMap N) (pushMap S)).ex

/-- Exact interpretation interface for a two-sorted structure in a one-sort
    FOL model with explicit sort ranges, no arithmetic assumptions. -/
structure SortedInterp (M : Model.{0,0}) (V : Type) [lang.Structure V] where
  num : M.Num→V
  str : M.Str→V
  num_inj : Function.Injective num
  str_inj : Function.Injective str
  num_range : ∀ v, RelMap (L:=lang) Rel.num ![v] ↔ ∃ a,num a=v
  str_range : ∀ v, RelMap (L:=lang) Rel.str ![v] ↔ ∃ a,str a=v
  zero_val : funMap (L:=lang) Func.zero Fin.elim0 = num M.zero
  one_val : funMap (L:=lang) Func.one Fin.elim0 = num M.one
  add_val : ∀ a b,funMap (L:=lang) Func.add ![num a,num b]=num (M.add a b)
  mul_val : ∀ a b,funMap (L:=lang) Func.mul ![num a,num b]=num (M.mul a b)
  len_val : ∀ a,funMap (L:=lang) Func.len ![str a]=num (M.length a)
  le_val : ∀ a b,RelMap (L:=lang) Rel.le ![num a,num b]↔M.le a b
  bit_val : ∀ a b,RelMap (L:=lang) Rel.bit ![num a,str b]↔M.bit a b

end
end ATG.LiteralFOL
