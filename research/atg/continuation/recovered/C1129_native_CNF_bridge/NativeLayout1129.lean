import NativeGrammar1129
import NativeCircuit1129
namespace NativeLayout1129
open NativeGrammar1129
abbrev Lit := NativeCircuit1129.Lit
abbrev Clause := NativeCircuit1129.Clause
abbrev CNF := NativeCircuit1129.CNF

def interiorLen : Clause→Nat
 | [] => 0
 | l::ls => l.1+3+interiorLen ls

def emitLits : Nat→Clause→List LitBlock
 | _,[]=>[]
 | s,l::ls=>⟨s,l.1,l.2⟩::emitLits (s+l.1+3) ls

theorem emit_lit_bounds (s : Nat) (ls : Clause) :
    ∀ l∈emitLits s ls,s≤l.pos ∧ l.endAt<s+interiorLen ls := by
  induction ls generalizing s with
  | nil => simp [emitLits]
  | cons a ls ih =>
    intro l hl
    simp only [emitLits,List.mem_cons] at hl
    rcases hl with rfl|hl
    · simp [LitBlock.endAt,interiorLen];omega
    · have h:=ih (s+a.1+3) l hl
      simp [interiorLen];omega

theorem emit_lit_cover (s : Nat) (ls : Clause) (j : Nat) (hj:s≤j) (he:j<s+interiorLen ls) :
    ∃ l∈emitLits s ls,InLit l j := by
  induction ls generalizing s with
  | nil => simp [interiorLen] at he;omega
  | cons a ls ih =>
    by_cases h:j<s+a.1+3
    · exact ⟨⟨s,a.1,a.2⟩,by simp [emitLits],by simp [InLit,LitBlock.endAt];omega⟩
    · obtain ⟨l,hl,hc⟩:=ih (s+a.1+3) (by omega) (by simp [interiorLen] at he;omega)
      exact ⟨l,by simp [emitLits,hl],hc⟩

theorem emit_lits_disjoint (s : Nat) (ls : Clause) :
    ∀ l∈emitLits s ls,∀ k∈emitLits s ls,l≠k→l.endAt<k.pos ∨ k.endAt<l.pos := by
  induction ls generalizing s with
  | nil => simp [emitLits]
  | cons a ls ih =>
    intro l hl k hk hne
    simp only [emitLits,List.mem_cons] at hl hk
    rcases hl with rfl|hl <;> rcases hk with rfl|hk
    · contradiction
    · have h:=emit_lit_bounds (s+a.1+3) ls k hk
      left; simp [LitBlock.endAt];omega
    · have h:=emit_lit_bounds (s+a.1+3) ls l hl
      right; simp [LitBlock.endAt];omega
    · exact ih (s+a.1+3) l hl k hk hne

def totalLen : CNF→Nat
 | [] => 0
 | c::f => 2+interiorLen c+totalLen f
def emitClauses : Nat→CNF→List ClauseBlock
 | _,[]=>[]
 | s,c::f=>⟨s,s+1+interiorLen c⟩::emitClauses (s+2+interiorLen c) f
def allLits : Nat→CNF→List LitBlock
 | _,[]=>[]
 | s,c::f=>emitLits (s+1) c ++ allLits (s+2+interiorLen c) f

theorem emit_clause_bounds (s : Nat) (f : CNF) :
    ∀ c∈emitClauses s f,s≤c.lo ∧ c.lo<c.hi ∧ c.hi<s+totalLen f := by
  induction f generalizing s with
  | nil => simp [emitClauses]
  | cons a f ih =>
    intro c hc
    simp only [emitClauses,List.mem_cons] at hc
    rcases hc with rfl|hc
    · simp [totalLen];omega
    · have h:=ih (s+2+interiorLen a) c hc
      simp [totalLen];omega

theorem emit_clause_cover (s : Nat) (f : CNF) (j : Nat) (hj:s≤j) (he:j<s+totalLen f) :
    ∃ c∈emitClauses s f,InClause c j := by
  induction f generalizing s with
  | nil => simp [totalLen] at he;omega
  | cons a f ih =>
    by_cases h:j<s+2+interiorLen a
    · exact ⟨⟨s,s+1+interiorLen a⟩,by simp [emitClauses],by simp [InClause];omega⟩
    · obtain ⟨c,hc,hj'⟩:=ih (s+2+interiorLen a) (by omega) (by simp [totalLen] at he;omega)
      exact ⟨c,by simp [emitClauses,hc],hj'⟩

theorem emit_clauses_disjoint (s : Nat) (f : CNF) :
    ∀ c∈emitClauses s f,∀ d∈emitClauses s f,c≠d→c.hi<d.lo ∨ d.hi<c.lo := by
  induction f generalizing s with
  | nil => simp [emitClauses]
  | cons a f ih =>
    intro c hc d hd hne
    simp only [emitClauses,List.mem_cons] at hc hd
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
    · contradiction
    · have h:=emit_clause_bounds (s+2+interiorLen a) f d hd
      left;simp;omega
    · have h:=emit_clause_bounds (s+2+interiorLen a) f c hc
      right;simp;omega
    · exact ih (s+2+interiorLen a) c hc d hd hne

theorem all_lits_contained (s : Nat) (f : CNF) :
    ∀ l∈allLits s f, ∃ c∈emitClauses s f,c.lo<l.pos ∧ l.endAt<c.hi := by
  induction f generalizing s with
  | nil => simp [allLits]
  | cons a f ih =>
    intro l hl
    simp only [allLits,List.mem_append] at hl
    rcases hl with hl|hl
    · have h:=emit_lit_bounds (s+1) a l hl
      exact ⟨⟨s,s+1+interiorLen a⟩,by simp [emitClauses],by simp;omega,by simp;omega⟩
    · obtain ⟨c,hc,ha,hb⟩:=ih (s+2+interiorLen a) l hl
      exact ⟨c,by simp [emitClauses,hc],ha,hb⟩

theorem all_lits_bounds (s : Nat) (f : CNF) :
    ∀ l∈allLits s f,s≤l.pos ∧ l.endAt<s+totalLen f := by
  intro l hl
  obtain ⟨c,hc,h1,h2⟩:=all_lits_contained s f l hl
  have h:=emit_clause_bounds s f c hc
  omega

theorem all_lits_disjoint (s : Nat) (f : CNF) :
    ∀ l∈allLits s f,∀ k∈allLits s f,l≠k→l.endAt<k.pos ∨ k.endAt<l.pos := by
  induction f generalizing s with
  | nil => simp [allLits]
  | cons a f ih =>
    intro l hl k hk hne
    simp only [allLits,List.mem_append] at hl hk
    rcases hl with hl|hl <;> rcases hk with hk|hk
    · exact emit_lits_disjoint (s+1) a l hl k hk hne
    · have h1:=emit_lit_bounds (s+1) a l hl
      have h2:=all_lits_bounds (s+2+interiorLen a) f k hk
      omega
    · have h1:=emit_lit_bounds (s+1) a k hk
      have h2:=all_lits_bounds (s+2+interiorLen a) f l hl
      omega
    · exact ih (s+2+interiorLen a) l hl k hk hne

theorem all_interior_cover (s : Nat) (f : CNF) :
    ∀ c∈emitClauses s f,∀ j,c.lo<j→j<c.hi→∃ l∈allLits s f,InLit l j := by
  induction f generalizing s with
  | nil => simp [emitClauses]
  | cons a f ih =>
    intro c hc j hj he
    simp only [emitClauses,List.mem_cons] at hc
    rcases hc with rfl|hc
    · obtain ⟨l,hl,hj'⟩:=emit_lit_cover (s+1) a j (by simp at hj;omega) (by simpa using he)
      exact ⟨l,by simp [allLits,hl],hj'⟩
    · obtain ⟨l,hl,hj'⟩:=ih (s+2+interiorLen a) c hc j hj he
      exact ⟨l,by simp [allLits,hl],hj'⟩

-- Propositional bounded address tests for the bit-comprehension emitter.
-- In the object argument each existential here ranges over token or
-- descriptor indices bounded by the fixed polynomial; classical choice
-- in this Lean specification is not used as a PV₁ operation.
def emitToken (f : CNF) (j : Nat) : Nat :=
  if ∃ c∈emitClauses 0 f,c.lo=j then 0 else
  if ∃ c∈emitClauses 0 f,c.hi=j then 1 else
  if ∃ l∈allLits 0 f,l.pos=j ∧ l.pol=true then 2 else
  if ∃ l∈allLits 0 f,l.pos=j ∧ l.pol=false then 3 else
  if ∃ l∈allLits 0 f,l.endAt=j then 5 else 4

theorem clause_boundary_no_literal (f : CNF) {c : ClauseBlock} (hc:c∈emitClauses 0 f)
    {l : LitBlock} (hl:l∈allLits 0 f) : ¬InLit l c.lo ∧ ¬InLit l c.hi := by
  obtain ⟨d,hd,ha,hb⟩:=all_lits_contained 0 f l hl
  by_cases h:d=c
  · subst d
    simp [InLit];omega
  · have hh:=emit_clauses_disjoint 0 f d hd c hc h
    have hcb:=emit_clause_bounds 0 f c hc
    simp [InLit];omega

theorem clause_end_exact (f : CNF) (c : ClauseBlock) (hc:c∈emitClauses 0 f) :
    emitToken f c.lo=0 ∧ emitToken f c.hi=1 := by
  have h0 : ∃ d∈emitClauses 0 f,d.lo=c.lo:=⟨c,hc,rfl⟩
  have h1 : ∃ d∈emitClauses 0 f,d.hi=c.hi:=⟨c,hc,rfl⟩
  have hh : ¬∃ d∈emitClauses 0 f,d.lo=c.hi := by
    rintro ⟨d,hd,he⟩
    by_cases h:d=c
    · subst d
      have :=emit_clause_bounds 0 f c hc
      omega
    · have hdj:=emit_clauses_disjoint 0 f d hd c hc h
      have :=emit_clause_bounds 0 f c hc
      have :=emit_clause_bounds 0 f d hd
      omega
  simp [emitToken,h0,h1,hh]

theorem lit_forbids_other (f : CNF) {l : LitBlock} (hl:l∈allLits 0 f) {j : Nat} (hj:InLit l j) :
    ¬(∃ c∈emitClauses 0 f,c.lo=j) ∧ ¬(∃ c∈emitClauses 0 f,c.hi=j) ∧
    (∀ k∈allLits 0 f,InLit k j→k=l) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨c,hc,h⟩;rw [←h] at hj;exact (clause_boundary_no_literal f hc hl).1 hj
  · rintro ⟨c,hc,h⟩;rw [←h] at hj;exact (clause_boundary_no_literal f hc hl).2 hj
  · intro k hk hj'
    by_cases h:k=l
    · exact h
    · have hdis:=all_lits_disjoint 0 f k hk l hl h
      rcases hj with ⟨h1,h2⟩;rcases hj' with ⟨h3,h4⟩
      omega

theorem lit_token_exact (f : CNF) (l : LitBlock) (hl:l∈allLits 0 f) :
    LitExact (emitToken f) l := by
  have hlen : l.pos<l.endAt:=by unfold LitBlock.endAt;omega
  have hp:=lit_forbids_other f hl (j:=l.pos) (by exact ⟨Nat.le_refl _,by omega⟩)
  have he:=lit_forbids_other f hl (j:=l.endAt) (by exact ⟨by omega,Nat.le_refl _⟩)
  have hs_at (b : Bool) (j : Nat) (hj:InLit l j)
      (hu:∀ k∈allLits 0 f,InLit k j→k=l) :
      (∃ k∈allLits 0 f,k.pos=j ∧ k.pol=b) ↔ (l.pos=j ∧ l.pol=b) := by
    constructor
    · rintro ⟨k,hk,hp,hb⟩
      have hkl:=hu k hk (by unfold InLit LitBlock.endAt;omega)
      subst k;exact ⟨hp,hb⟩
    · exact fun h=>⟨l,hl,h⟩
  have he_at (j : Nat) (hj:InLit l j)
      (hu:∀ k∈allLits 0 f,InLit k j→k=l) :
      (∃ k∈allLits 0 f,k.endAt=j) ↔ l.endAt=j := by
    constructor
    · rintro ⟨k,hk,he⟩
      have hkl:=hu k hk (by unfold InLit LitBlock.endAt at *;omega)
      subst k;exact he
    · exact fun h=>⟨l,hl,h⟩
  refine ⟨?_,?_,?_⟩
  · unfold emitToken sign
    simp only [if_neg hp.1,if_neg hp.2.1,hs_at true _ ⟨Nat.le_refl _,by omega⟩ hp.2.2,
      hs_at false _ ⟨Nat.le_refl _,by omega⟩ hp.2.2]
    cases l.pol <;> simp
  · unfold emitToken
    simp only [if_neg he.1,if_neg he.2.1,hs_at true _ ⟨by omega,Nat.le_refl _⟩ he.2.2,
      hs_at false _ ⟨by omega,Nat.le_refl _⟩ he.2.2,he_at _ ⟨by omega,Nat.le_refl _⟩ he.2.2]
    simp [show l.pos≠l.endAt by omega]
  · intro j hj hj'
    have hin : InLit l j:=⟨by omega,by omega⟩
    have h:=lit_forbids_other f hl hin
    unfold emitToken
    simp only [if_neg h.1,if_neg h.2.1,hs_at true _ hin h.2.2,hs_at false _ hin h.2.2,he_at _ hin h.2.2]
    simp [show l.pos≠j by omega,show l.endAt≠j by omega]

def literalLayout (f : CNF) : Layout (totalLen f) (emitToken f) where
  clauses := emitClauses 0 f
  lits := allLits 0 f
  c_nonempty := fun c hc=>by have h:=emit_clause_bounds 0 f c hc;omega
  c_disjoint := emit_clauses_disjoint 0 f
  c_cover := fun j hj=>emit_clause_cover 0 f j (by omega) (by omega)
  c_ends := clause_end_exact f
  l_disjoint := all_lits_disjoint 0 f
  l_exact := lit_token_exact f
  l_contained := all_lits_contained 0 f
  interior_cover := all_interior_cover 0 f

theorem all_raw_windows_exact (f : CNF) (s e : Nat) :
    RawClause (emitToken f) (totalLen f) s e ↔
    ∃ c∈emitClauses 0 f,c.lo=s ∧ c.hi=e :=
  clause_exact (literalLayout f) s e

#print axioms emit_lit_bounds
#print axioms emit_lit_cover
#print axioms emit_lits_disjoint
#print axioms emit_clause_bounds
#print axioms emit_clause_cover
#print axioms emit_clauses_disjoint
#print axioms all_lits_contained
#print axioms all_lits_bounds
#print axioms all_lits_disjoint
#print axioms all_interior_cover
#print axioms clause_boundary_no_literal
#print axioms clause_end_exact
#print axioms lit_forbids_other
#print axioms lit_token_exact
#print axioms literalLayout
#print axioms all_raw_windows_exact
end NativeLayout1129
