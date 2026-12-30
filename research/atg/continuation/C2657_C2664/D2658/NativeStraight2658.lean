import BinaryPVFormation
namespace D2658
open ATG.BinaryPVCut ATG.BinaryPVFormation
noncomputable section

-- Exact syntax class of actual historical formed codes, not substitute grammar.
mutual
def straightCode : {n : Nat}→Code n→Prop
  | _,.zero=>True
  | _,.succ=>True
  | _,.add=>True
  | _,.mul=>True
  | _,.len=>True
  | _,.msp=>True
  | _,.smash=>True
  | _,.compose t=>straightTerm t
  | _,.notation ..=>False
def straightTerm : {n : Nat}→Term n→Prop
  | _,.var _=>True
  | _,.app f t=>straightCode f ∧ ∀ j,straightTerm (t j)
end

-- Closure on whole input-indexed families. At this level a predicate
-- denotes an actual resource class, not membership of individual naturals.
structure Closed (S:(Nat→Nat)→Prop) : Prop where
  zero : S (fun _=>0)
  succ : ∀ {a},S a→S (fun i=>a i+1)
  add : ∀ {a b},S a→S b→S (fun i=>a i+b i)
  mul : ∀ {a b},S a→S b→S (fun i=>a i*b i)
  len : ∀ {a},S a→S (fun i=>(a i).size)
  msp : ∀ {a b},S a→S b→S (fun i=>ATG.BinaryPVCut.msp (a i) (b i))
  smash : ∀ {a b},S a→S b→S (fun i=>ATG.BinaryPVCut.smash (a i) (b i))

def goodSeq (S:(Nat→Nat)→Prop) {n:Nat}(f:Args n→Nat) : Prop :=
  ∀ x : Fin n→Nat→Nat, (∀ j,S (x j)) → S (fun i=>f (fun j=>x j i))

mutual
theorem straight_preserves {S} (C:Closed S) : {n:Nat}→(f:Code n)→straightCode f→goodSeq S (evalCode f)
  | _,.zero,_=>fun _ _=>C.zero
  | _,.succ,_=>fun x h=>C.succ (h 0)
  | _,.add,_=>fun x h=>C.add (h 0) (h 1)
  | _,.mul,_=>fun x h=>C.mul (h 0) (h 1)
  | _,.len,_=>fun x h=>C.len (h 0)
  | _,.msp,_=>fun x h=>C.msp (h 0) (h 1)
  | _,.smash,_=>fun x h=>C.smash (h 0) (h 1)
  | _,.compose t,h=>straightTerm_preserves C t h
  | _,.notation ..,h=>False.elim h
theorem straightTerm_preserves {S} (C:Closed S) : {n:Nat}→(t:Term n)→straightTerm t→goodSeq S (evalTerm t)
  | _,.var j,_=>fun _ h=>h j
  | _,.app f t,h=>fun x hx=>
    straight_preserves C f h.1 (fun j i=>evalTerm (t j) (fun k=>x k i))
      (fun j=>straightTerm_preserves C (t j) (h.2 j) x hx)
end

#print axioms straight_preserves
#print axioms straightTerm_preserves
end
end D2658
