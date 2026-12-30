import Std
namespace Restriction2687
inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
  deriving DecidableEq

inductive Atom where
  | const : Bool → Atom
  | var : Lit → Atom

def evalLit (v : Nat→Bool) : Lit→Bool
  | .pos i => v i
  | .neg i => !(v i)

def notLit : Lit→Lit
  | .pos i => .neg i
  | .neg i => .pos i

def evalAtom (v : Nat→Bool) : Atom→Bool
  | .const b => b
  | .var l => evalLit v l

def notAtom : Atom→Atom
  | .const b => .const (!b)
  | .var l => .var (notLit l)

def mapped (s : Nat→Atom) : Lit→Atom
  | .pos i => s i
  | .neg i => notAtom (s i)

theorem negate_eval (v : Nat→Bool) (a : Atom) :
    evalAtom v (notAtom a)= !(evalAtom v a) := by
  cases a with
  | const b => rfl
  | var l => cases l <;> simp [evalAtom,notAtom,notLit,evalLit]

theorem literal_commutes (s : Nat→Atom) (v : Nat→Bool) (l : Lit) :
    evalAtom v (mapped s l) = evalLit (fun i=>evalAtom v (s i)) l := by
  cases l with
  | pos i => rfl
  | neg i => exact negate_eval v (s i)

/-- none stands for a clause satisfied by a true constant; false constants disappear. -/
def reduce (s : Nat→Atom) : List Lit→Option (List Lit)
  | [] => some []
  | l::ls =>
    match mapped s l with
    | .const true => none
    | .const false => reduce s ls
    | .var x => (reduce s ls).map (fun xs => x::xs)

def evalClause (v : Nat→Bool) (xs : List Lit) : Bool :=
  xs.any (evalLit v)

def evalReduced (v : Nat→Bool) : Option (List Lit)→Bool
  | none => true
  | some ls => evalClause v ls

theorem reduce_correct (s : Nat→Atom) (v : Nat→Bool) (C : List Lit) :
    evalReduced v (reduce s C) = evalClause (fun i=>evalAtom v (s i)) C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
    change evalReduced v (reduce s (l::ls)) =
      (evalLit (fun i=>evalAtom v (s i)) l || evalClause (fun i=>evalAtom v (s i)) ls)
    rw [← literal_commutes s v l, ← ih]
    simp only [reduce]
    cases hm : mapped s l with
    | const b => cases b <;> simp [hm,evalAtom,evalReduced]
    | var x =>
      cases hr : reduce s ls <;> simp [hm,hr,evalAtom,evalReduced,evalClause]

def recordCost (cost : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => recordCost cost n + cost n

theorem emitted_record_bound (n : Nat) (cost : Nat→Nat)
    (h : ∀ i<n, cost i ≤ 3) : recordCost cost n ≤ 3*n := by
  induction n with
  | zero => simp [recordCost]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [recordCost]
    omega

#print axioms literal_commutes
#print axioms reduce_correct
#print axioms emitted_record_bound
end Restriction2687

namespace Restriction2687

def foldAnd (a b : Atom) : Option Atom :=
  match a,b with
  | .const false,_ => some (.const false)
  | _, .const false => some (.const false)
  | .const true,x => some x
  | x,.const true => some x
  | .var l,.var r =>
    if l=r then some (.var l)
    else if r=notLit l then some (.const false) else none

theorem folded_extension_correct (v : Nat→Bool) (a b c : Atom)
    (h : foldAnd a b = some c) : evalAtom v c = (evalAtom v a && evalAtom v b) := by
  cases a with
  | const x =>
    cases b with
    | const y => cases x <;> cases y <;> simp [foldAnd] at h <;> subst c <;> simp [evalAtom]
    | var r => cases x <;> simp [foldAnd] at h <;> subst c <;> simp [evalAtom]
  | var l =>
    cases b with
    | const y =>
      cases y <;> simp [foldAnd] at h <;> subst c <;> simp [evalAtom]
    | var r =>
      by_cases he : l=r
      · subst r
        simp [foldAnd] at h
        subst c
        simp [evalAtom]
      · by_cases hn : r=notLit l
        · subst r
          simp [foldAnd,he] at h
          subst c
          have h0 := negate_eval v (.var l)
          change evalLit v (notLit l) = !evalLit v l at h0
          simp [evalAtom,h0]
        · simp [foldAnd,he,hn] at h

theorem anchored_satisfiability_iff {W A : Type} (P : W→Prop) (Q : A→Prop)
    (total : ∃ a, Q a) : (∃ w a, P w ∧ Q a) ↔ ∃ w, P w := by
  constructor
  · intro h
    obtain ⟨w,a,hw,ha⟩ := h
    exact ⟨w,hw⟩
  · intro h
    obtain ⟨w,hw⟩ := h
    obtain ⟨a,ha⟩ := total
    exact ⟨w,a,hw,ha⟩

#print axioms folded_extension_correct
#print axioms anchored_satisfiability_iff
end Restriction2687
