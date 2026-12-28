import NativeCircuit1129
import Wrapper1130
namespace Verifier1130
open NativeCircuit1129
-- Macro-level view of the exact cursor and finite flags. It contracts the
-- three native input bit scans per token, and the cap/read/rewind macro.
inductive State where
 | outside (seen cap : Bool)
 | inside (hit cap : Bool)
 | first (sg hit cap : Bool)
 | stroke (sg hit cap : Bool) (r : Nat)
 | failed
 deriving Repr, DecidableEq

def step (o : List Bool) : State→Nat→State
 | .outside _ cap,0 => .inside false cap
 | .inside hit cap,1 => if hit then .outside true cap else .failed
 | .inside hit cap,2 => .first true hit cap
 | .inside hit cap,3 => .first false hit cap
 | .first sg hit cap,4 => .stroke sg hit cap 1
 | .stroke sg hit cap r,4 => if r≤o.length then .stroke sg hit cap (r+1) else .failed
 | .stroke sg hit cap r,5 =>
    if r≤o.length then
      .inside (hit || ((o.getD (r-1) false)==sg)) (cap || (r==o.length))
    else .failed
 | _,_ => .failed

def run (o : List Bool) : State→List Nat→State
 | s,[]=>s
 | s,t::ts=>run o (step o s t) ts

def finish (o : List Bool) : State→Bool
 | .outside seen cap => if seen then cap else o.isEmpty
 | _ => false

theorem run_append (o : List Bool) (s : State) (ts us : List Nat) :
    run o s (ts++us)=run o (run o s ts) us := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih=>simp [run,ih]

theorem failure_frozen (o : List Bool) (ts : List Nat) :
    run o .failed ts=.failed := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [run,step,ih]

theorem strokes_good (o : List Bool) (sg hit cap : Bool) (r k : Nat)
    (h:r+k≤o.length+1) :
    run o (.stroke sg hit cap r) (List.replicate k 4)=.stroke sg hit cap (r+k) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hr:r≤o.length:=by omega
    simp only [List.replicate_succ,run,step,if_pos hr]
    rw [ih (r+1) (by omega)]
    congr 1;omega

theorem strokes_bad (o : List Bool) (sg hit cap : Bool) (r k : Nat)
    (h:o.length+1<r+k) (hr:r≤o.length+1) :
    run o (.stroke sg hit cap r) (List.replicate k 4)=.failed := by
  induction k generalizing r with
  | zero=>omega
  | succ k ih =>
    by_cases hrr:r≤o.length
    · simp only [List.replicate_succ,run,step,if_pos hrr]
      exact ih (r+1) (by omega) (by omega)
    · simp [List.replicate_succ,run,step,hrr,failure_frozen]

theorem literal_exact (o : List Bool) (l : Lit) (hit cap : Bool) :
    run o (.inside hit cap) (litTokens l)=
      if l.1<o.length then
        .inside (hit || (o.getD l.1 false==l.2)) (cap || (l.1+1==o.length))
      else .failed := by
  rcases l with ⟨n,p⟩
  unfold litTokens
  simp only [List.singleton_append,List.replicate_succ,run,step]
  cases p <;> simp only [Bool.false_eq_true,if_false,if_true,↓reduceIte,step] <;>
    rw [run_append] <;> simp only [run,step]
  all_goals
    by_cases h:n<o.length
    · rw [strokes_good _ _ _ _ _ _ (by omega)]
      simp [run,step,h,show 1+n≤o.length by omega,show n+1≤o.length by omega,Nat.add_comm]
    · by_cases he:n=o.length
      · subst n
        rw [strokes_good _ _ _ _ _ _ (by omega)]
        simp [run,step,show ¬1+o.length≤o.length by omega]
      · rw [strokes_bad _ _ _ _ _ _ (by omega) (by omega)]
        simp [run,step,h]

-- Accumulates signed literal hits and exact-max-name hits, rejecting
-- immediately if any name lies outside the physical assignment.
def semanticLits (o : List Bool) : List Lit→Bool→Bool→Option (Bool×Bool)
 | [],h,c=>some (h,c)
 | l::ls,h,c=>if l.1<o.length then
    semanticLits o ls (h || (o.getD l.1 false==l.2)) (c || (l.1+1==o.length))
    else none

theorem scan_lits_exact (o : List Bool) (ls : List Lit) (h c : Bool) :
    run o (.inside h c) (ls.flatMap litTokens)=
       match semanticLits o ls h c with
       | some (a,b) => .inside a b
       | none => .failed := by
  induction ls generalizing h c with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,run_append,literal_exact]
    by_cases hh:l.1<o.length
    · simp only [if_pos hh,semanticLits]
      exact ih _ _
    · simp [hh,semanticLits,failure_frozen]

def semanticClauses (o : List Bool) : CNF→Bool→Option Bool
 | [],cap=>some cap
 | c::f,cap=>
   match semanticLits o c false cap with
   | some (true,b)=>semanticClauses o f b
   | _=>none

theorem scan_clause_exact (o : List Bool) (c : Clause) (seen cap : Bool) :
    run o (.outside seen cap) (clauseTokens c)=
      match semanticLits o c false cap with
      | some (true,b)=>.outside true b
      | _=>.failed := by
  simp only [clauseTokens,List.singleton_append,run,step]
  rw [run_append]
  simp only [run,step]
  rw [scan_lits_exact]
  cases h:semanticLits o c false cap with
  | none=>rfl
  | some pair=>rcases pair with ⟨a,b⟩;cases a <;> rfl

theorem scan_cnf_exact (o : List Bool) (f : CNF) (seen cap : Bool) :
    run o (.outside seen cap) (tokens f)=
      match semanticClauses o f cap with
      | some b => .outside (seen || !f.isEmpty) b
      | none =>.failed := by
  induction f generalizing seen cap with
  | nil => cases seen <;> rfl
  | cons c f ih =>
    change run o (.outside seen cap) (clauseTokens c ++ tokens f)=_
    rw [run_append,scan_clause_exact]
    unfold semanticClauses
    cases h:semanticLits o c false cap with
    | none=>simp [failure_frozen]
    | some p =>
      rcases p with ⟨a,b⟩
      cases a
      · simp [failure_frozen]
      · rw [ih true b]
        simp

-- Closed semantic form: exact maximum is witnessed, all named variables
-- in range and every clause has a matching signed literal.
def namesOK (o : List Bool) (ls : List Lit) : Bool := ls.all fun l=>l.1<o.length
def hits (o : List Bool) (ls : List Lit) : Bool := ls.any fun l=>o.getD l.1 false==l.2
def maxHits (o : List Bool) (ls : List Lit) : Bool := ls.any fun l=>l.1+1==o.length

theorem semantic_literals_closed (o : List Bool) (ls : List Lit) (h c : Bool) :
    semanticLits o ls h c=
      if namesOK o ls then some (h || hits o ls,c || maxHits o ls) else none := by
  induction ls generalizing h c with
  | nil => simp [semanticLits,namesOK,hits,maxHits]
  | cons l ls ih =>
    by_cases hh:l.1<o.length
    · simp [semanticLits,namesOK,hits,maxHits,hh,ih,Bool.or_assoc]
      rw [show decide (l.fst<o.length)=true from decide_eq_true hh]
      rfl
    · simp [semanticLits,namesOK,hh]

def clausesOK (o : List Bool) (f : CNF) : Bool :=
  f.all fun c=>namesOK o c && hits o c
def maxHitFormula (o : List Bool) (f : CNF) : Bool := f.any (maxHits o)

theorem semantic_clauses_closed (o : List Bool) (f : CNF) (c : Bool) :
    semanticClauses o f c=
      if clausesOK o f then some (c || maxHitFormula o f) else none := by
  induction f generalizing c with
  | nil => simp [semanticClauses,clausesOK,maxHitFormula]
  | cons l f ih =>
    simp only [semanticClauses,semantic_literals_closed,clausesOK,maxHitFormula,List.all_cons,List.any_cons,
      Bool.false_or]
    cases h:namesOK o l <;> cases hh:hits o l <;> simp [h,hh,ih,Bool.or_assoc,clausesOK,maxHitFormula,List.all_eq_true]

theorem verifier_compiled_exact (o : List Bool) (f : CNF) :
    finish o (run o (.outside false false) (tokens f))=
      if f.isEmpty then o.isEmpty else clausesOK o f && maxHitFormula o f := by
  rw [scan_cnf_exact,semantic_clauses_closed]
  cases f with
  | nil=>simp [clausesOK,maxHitFormula,finish]
  | cons a f =>
    cases h:clausesOK o (a::f) <;> simp [h,finish]

#print axioms run_append
#print axioms failure_frozen
#print axioms strokes_good
#print axioms strokes_bad
#print axioms literal_exact
#print axioms scan_lits_exact
#print axioms scan_clause_exact
#print axioms scan_cnf_exact
#print axioms semantic_literals_closed
#print axioms semantic_clauses_closed
#print axioms verifier_compiled_exact
end Verifier1130
