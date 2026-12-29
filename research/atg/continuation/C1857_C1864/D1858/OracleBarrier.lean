import Std

-- Finite candidate-query plus final-guess counting bound.
theorem query_plus_guess (n q hit : Nat) (h : hit ≤ q) (g : n ≤ hit+1) :
    n ≤ q+1 := by omega

-- Averaging a finite exceptional set: if each of three covers vanishes
-- after scaling, their total bound also vanishes at that scale.
theorem bad_event_union (a b c e A B C : Nat)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (h : A+B+C ≤ e) : a+b+c ≤ e := by omega

-- Decision tree with a genuine adaptive branch. DNF terms are lists of
-- signed bit tests; union of the two branch term lists is exact.
inductive DT where
  | leaf : Bool → DT
  | node : Nat → DT → DT → DT

def runTree (bits : Nat → Bool) : DT → Bool
  | .leaf b => b
  | .node v l r => if bits v then runTree bits r else runTree bits l

def acceptingTerms : DT → List (List (Nat × Bool))
  | .leaf b => if b then [[]] else []
  | .node v l r =>
    (acceptingTerms l).map (fun t => (v,false)::t) ++
    (acceptingTerms r).map (fun t => (v,true)::t)

def termTrue (bits : Nat → Bool) (t : List (Nat × Bool)) : Bool :=
  t.all (fun lit => bits lit.1 == lit.2)

theorem decision_tree_dnf (bits : Nat → Bool) (tree : DT) :
    (acceptingTerms tree).any (termTrue bits) = runTree bits tree := by
  induction tree with
  | leaf b => cases b <;> rfl
  | node v l r ihl ihr =>
    simp only [acceptingTerms, runTree, List.any_append, List.any_map]
    have hl : (termTrue bits ∘ fun t => (v,false)::t) =
        (fun t => (bits v == false) && termTrue bits t) := by
      funext t; rfl
    have hr : (termTrue bits ∘ fun t => (v,true)::t) =
        (fun t => (bits v == true) && termTrue bits t) := by
      funext t; rfl
    rw [hl,hr]
    cases h : bits v <;> simp [ihl, ihr]

#print axioms query_plus_guess
#print axioms bad_event_union
#print axioms decision_tree_dnf
