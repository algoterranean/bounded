import Lean
namespace NativeGrammar1129

-- Token 0 opens a clause, 1 closes, 2/3 are signs, 4 a unary
-- stroke, and 5 terminates a literal. Each actual token is three bits.
def sign (p : Bool) : Nat := if p then 2 else 3
structure LitBlock where
  pos : Nat
  name : Nat
  pol : Bool
  deriving Repr
def LitBlock.endAt (l : LitBlock) := l.pos+l.name+2
def InLit (l : LitBlock) (j : Nat) := l.pos≤j ∧ j≤l.endAt
def LitExact (t : Nat→Nat) (l : LitBlock) : Prop :=
  t l.pos=sign l.pol ∧ t l.endAt=5 ∧
  ∀ j, l.pos<j → j<l.endAt → t j=4
structure ClauseBlock where
  lo : Nat
  hi : Nat -- inclusive closer
  deriving Repr
def InClause (c : ClauseBlock) (j : Nat) := c.lo≤j ∧ j≤c.hi

-- A certificate from prefix sums of the actual unary literal lengths
-- and clause lengths. Unlike the literal verifier, these auxiliary
-- intervals are *only* used in the proof, not in the target formula.
structure Layout (N : Nat) (t : Nat→Nat) where
  clauses : List ClauseBlock
  lits : List LitBlock
  c_nonempty : ∀ c∈clauses,c.lo<c.hi ∧ c.hi<N
  c_disjoint : ∀ c∈clauses,∀ d∈clauses,c≠d→ c.hi<d.lo ∨ d.hi<c.lo
  c_cover : ∀ j<N,∃ c∈clauses,InClause c j
  c_ends : ∀ c∈clauses,t c.lo=0 ∧ t c.hi=1
  l_disjoint : ∀ l∈lits,∀ k∈lits,l≠k→l.endAt<k.pos ∨ k.endAt<l.pos
  l_exact : ∀ l∈lits,LitExact t l
  l_contained : ∀ l∈lits,∃ c∈clauses,c.lo<l.pos ∧ l.endAt<c.hi
  interior_cover : ∀ c∈clauses,∀ j,c.lo<j→j<c.hi→∃ l∈lits,InLit l j

-- Exactly the content of the source RawLiteralI, with equivalent
-- interval notation for the positive unary strokes and in-window bounds.
def RawLit (t : Nat→Nat) (s e i n : Nat) (p : Bool) : Prop :=
  s≤i ∧ i+n+2≤e ∧ t i=sign p ∧ t (i+n+2)=5 ∧
  ∀ j,i<j→j<i+n+2→t j=4

-- ClauseGrammarI in global coordinates: in-range start/end, unique
-- actual tokens, and every interior token belongs to a literal.
def RawClause (t : Nat→Nat) (N s e : Nat) : Prop :=
  s≤e ∧ e<N ∧ t s=0 ∧ t e=1 ∧
  ∀ j,s<j→j<e→∃ i n p,RawLit t s e i n p ∧ i≤j ∧ j≤i+n+2 ∧ s<i ∧ i+n+2<e

def Hit (t : Nat→Nat) (a : Nat→Bool) (s e : Nat) : Prop :=
  ∃ i n p,RawLit t s e i n p ∧ a n=p

theorem sign_values (p : Bool) : sign p=2 ∨ sign p=3 := by cases p <;> simp [sign]
theorem sign_inj {p q : Bool} (h : sign p=sign q) : p=q := by
  cases p <;> cases q <;> simp [sign] at h ⊢

theorem literal_token_cases {t : Nat→Nat} {l : LitBlock} (h : LitExact t l) {j : Nat} (hj : InLit l j) :
    (j=l.pos ∧ t j=sign l.pol) ∨ (j=l.endAt ∧ t j=5) ∨
      (l.pos<j ∧ j<l.endAt ∧ t j=4) := by
  rcases hj with ⟨ha,hb⟩
  by_cases hl:j=l.pos
  · left;exact ⟨hl,hl ▸ h.1⟩
  by_cases hr:j=l.endAt
  · exact Or.inr (Or.inl ⟨hr,hr ▸ h.2.1⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega,h.2.2 _ (by omega) (by omega)⟩)

theorem literal_token_range {t : Nat→Nat} {l : LitBlock} (h : LitExact t l) {j : Nat} (hj : InLit l j) :
    2≤t j ∧ t j≤5 := by
  rcases literal_token_cases h hj with h|h|h
  · rcases sign_values l.pol with hs|hs <;> omega
  · omega
  · omega

theorem interior_range {N t} (L : Layout N t) {c : ClauseBlock} (hc : c∈L.clauses) {j : Nat}
    (ha:c.lo<j) (hb:j<c.hi) : 2≤t j ∧ t j≤5 := by
  obtain ⟨l,hl,hj⟩ := L.interior_cover c hc j ha hb
  exact literal_token_range (L.l_exact l hl) hj

theorem token_range {N t} (L : Layout N t) {j : Nat} (hj:j<N) : t j≤5 := by
  obtain ⟨c,hc,ha,hb⟩:=L.c_cover j hj
  by_cases hs:j=c.lo
  · rw [hs,(L.c_ends c hc).1];decide
  by_cases he:j=c.hi
  · rw [he,(L.c_ends c hc).2];decide
  exact (interior_range L hc (by omega) (by omega)).2

theorem interior_not_delimiter {t : Nat→Nat} {N s e j : Nat} (h : RawClause t N s e)
    (hs:s<j) (he:j<e) : t j≠0 ∧ t j≠1 := by
  obtain ⟨i,n,p,hl,hi,hj,_,_⟩:=h.2.2.2.2 j hs he
  have hcase := literal_token_cases (l:=⟨i,n,p⟩) (by exact hl.2.2) (by exact ⟨hi,hj⟩)
  have hr:=literal_token_range (l:=⟨i,n,p⟩) (by exact hl.2.2) (by exact ⟨hi,hj⟩)
  omega

-- If an actual word satisfies the raw ClauseGrammar local formula,
-- it is exactly one serialized clause; spanning or truncating a
-- clause cannot work, because an opener/closer would lie inside.
theorem raw_clause_reverse {N t} (L : Layout N t) {s e : Nat} (h:RawClause t N s e) :
    ∃ c∈L.clauses,c.lo=s ∧ c.hi=e := by
  obtain ⟨c,hc,hs,he⟩:=L.c_cover s (by have :=h.1;have :=h.2.1;omega)
  have ends:=L.c_ends c hc
  have hcs : c.lo=s := by
    by_cases hh:c.lo=s
    · exact hh
    exfalso
    by_cases heq:s=c.hi
    · have hz:=h.2.2.1
      rw [heq,ends.2] at hz
      omega
    · have hr:=interior_range L hc (j:=s) (by omega) (by omega)
      have hz:=h.2.2.1
      omega
  refine ⟨c,hc,hcs,?_⟩
  by_cases hcend:c.hi=e
  · exact hcend
  exfalso
  by_cases hh:e<c.hi
  · have hs' : c.lo<e := by
      have h1:=h.2.2.1;have h2:=h.2.2.2.1
      by_cases hn:c.lo<e
      · exact hn
      exfalso
      have eq:e=s:=by have :=h.1; omega
      rw [eq,h1] at h2
      contradiction
    have hr:=interior_range L hc hs' hh
    have he1:=h.2.2.2.1
    omega
  · have hh' : c.hi<e:=by omega
    have hn:=interior_not_delimiter h (j:=c.hi) (by have := L.c_nonempty c hc;omega) hh'
    exact hn.2 ends.2

theorem raw_lit_reverse {N t} (L : Layout N t) {s e i n : Nat} {p : Bool}
    (he:e<N) (h : RawLit t s e i n p) :
    ∃ l∈L.lits,l.pos=i ∧ l.name=n ∧ l.pol=p := by
  obtain ⟨c,hc,hi,hic⟩:=L.c_cover i (by have :=h.2.1;omega)
  have hcend:=L.c_ends c hc
  have hsign:=sign_values p
  have hil:c.lo<i:=by
    by_cases hn:c.lo<i
    · exact hn
    exfalso
    have eq:i=c.lo:=by omega
    have ht:=h.2.2.1
    rw [eq,hcend.1] at ht
    omega
  have hir:i<c.hi:=by
    by_cases hn:i<c.hi
    · exact hn
    exfalso
    have eq:i=c.hi:=by omega
    have ht:=h.2.2.1
    rw [eq,hcend.2] at ht
    omega
  obtain ⟨l,hl,hiL⟩:=L.interior_cover c hc i hil hir
  have hex:=L.l_exact l hl
  have hcse:=literal_token_cases hex hiL
  have hp:l.pos=i:=by
    rcases hcse with hs|hs|hs
    · omega
    · have :=h.2.2.1;omega
    · have :=h.2.2.1;omega
  have hpol:l.pol=p:=by
    apply sign_inj
    rw [←hex.1,hp,h.2.2.1]
  have hend:l.endAt=i+n+2:=by
    by_cases hn:l.endAt=i+n+2
    · exact hn
    exfalso
    by_cases hh:i+n+2<l.endAt
    · have ht:=hex.2.2 (i+n+2) (by omega) hh
      have ht' :=h.2.2.2.1
      omega
    · have hh':l.endAt<i+n+2:=by omega
      have hstart:i<l.endAt:=by unfold LitBlock.endAt;omega
      have ht:=h.2.2.2.2 l.endAt hstart hh'
      have ht':=hex.2.1
      omega
  have hname:l.name=n:=by unfold LitBlock.endAt at hend;omega
  exact ⟨l,hl,hp,hname,hpol⟩

theorem raw_lit_forward {N t} (L : Layout N t) {l : LitBlock} (hl:l∈L.lits)
    {s e : Nat} (hs:s≤l.pos) (he:l.endAt≤e) :
    RawLit t s e l.pos l.name l.pol := by
  exact ⟨hs,he,L.l_exact l hl⟩

-- Each covered interior position uses a literal completely in the
-- very same clause. No literal can cross a delimiter in a valid layout.
theorem interior_lit_contained {N t} (L : Layout N t) {c : ClauseBlock} (hc:c∈L.clauses)
    {l : LitBlock} (hl:l∈L.lits) {j : Nat} (hj:InLit l j) (hs:c.lo<j) (he:j<c.hi) :
    c.lo<l.pos ∧ l.endAt<c.hi := by
  obtain ⟨d,hd,hds,hde⟩:=L.l_contained l hl
  rcases hj with ⟨hj1,hj2⟩
  by_cases h:d=c
  · subst d;exact ⟨hds,hde⟩
  · rcases L.c_disjoint d hd c hc h with h|h <;> omega

theorem raw_clause_forward {N t} (L : Layout N t) {c : ClauseBlock} (hc:c∈L.clauses) :
    RawClause t N c.lo c.hi := by
  have h:=L.c_nonempty c hc
  have hs:=L.c_ends c hc
  refine ⟨by omega,h.2,hs.1,hs.2,?_⟩
  intro j hj he
  obtain ⟨l,hl,hj'⟩:=L.interior_cover c hc j hj he
  obtain ⟨ha,hb⟩:=interior_lit_contained L hc hl hj' hj he
  exact ⟨l.pos,l.name,l.pol,raw_lit_forward L hl (by omega) (by omega),hj'.1,hj'.2,ha,hb⟩

theorem clause_exact {N t} (L : Layout N t) (s e : Nat) :
    RawClause t N s e ↔ ∃ c∈L.clauses,c.lo=s ∧ c.hi=e := by
  constructor
  · exact raw_clause_reverse L
  · rintro ⟨c,hc,rfl,rfl⟩
    exact raw_clause_forward L hc

theorem clause_hit_exact {N t} (L : Layout N t) (a : Nat→Bool) (c : ClauseBlock) (hc:c∈L.clauses) :
    Hit t a c.lo c.hi ↔ ∃ l∈L.lits,c.lo≤l.pos ∧ l.endAt≤c.hi ∧ a l.name=l.pol := by
  constructor
  · rintro ⟨i,n,p,h,hp⟩
    obtain ⟨l,hl,hli,hln,hlp⟩:=raw_lit_reverse L (L.c_nonempty c hc).2 h
    refine ⟨l,hl,?_,?_,?_⟩
    · rw [hli];exact h.1
    · unfold LitBlock.endAt;rw [hli,hln];exact h.2.1
    · rw [hln,hlp];exact hp
  · rintro ⟨l,hl,hs,he,hv⟩
    exact ⟨l.pos,l.name,l.pol,raw_lit_forward L hl hs he,hv⟩

-- Exact source global grammar: every position belongs to a valid clause.
theorem raw_global_cover {N t} (L : Layout N t) (j : Nat) (hj:j<N) :
    ∃ s e,s≤j ∧ j≤e ∧ RawClause t N s e := by
  obtain ⟨c,hc,hs,he⟩:=L.c_cover j hj
  exact ⟨c.lo,c.hi,hs,he,raw_clause_forward L hc⟩

theorem global_sat_exact {N t} (L : Layout N t) (a : Nat→Bool) :
    (∀ s e,RawClause t N s e→Hit t a s e) ↔
    (∀ c∈L.clauses,∃ l∈L.lits,c.lo≤l.pos ∧ l.endAt≤c.hi ∧ a l.name=l.pol) := by
  constructor
  · intro h c hc
    exact (clause_hit_exact L a c hc).mp (h _ _ (raw_clause_forward L hc))
  · intro h s e hc
    obtain ⟨c,hm,rfl,rfl⟩:=raw_clause_reverse L hc
    exact (clause_hit_exact L a c hm).mpr (h c hm)

theorem cap_exact {N t} (L : Layout N t) (m : Nat)
    (hb : ∀ l∈L.lits,l.name≤m) (ht : ∃ l∈L.lits,l.name=m) :
    (∀ s e i n p,RawClause t N s e→RawLit t s e i n p→n≤m) ∧
    (∃ s e i p,RawClause t N s e ∧ RawLit t s e i m p) := by
  constructor
  · intro s e i n p hc hl
    obtain ⟨l,hm,_,hn,_⟩:=raw_lit_reverse L hc.2.1 hl
    rw [←hn];exact hb l hm
  · obtain ⟨l,hl,hn⟩:=ht
    obtain ⟨c,hc,hs,he⟩:=L.l_contained l hl
    refine ⟨c.lo,c.hi,l.pos,l.pol,raw_clause_forward L hc,?_⟩
    rw [←hn]
    exact raw_lit_forward L hl (by omega) (by omega)

#print axioms literal_token_cases
#print axioms literal_token_range
#print axioms interior_range
#print axioms token_range
#print axioms interior_not_delimiter
#print axioms raw_clause_reverse
#print axioms raw_lit_reverse
#print axioms raw_lit_forward
#print axioms interior_lit_contained
#print axioms raw_clause_forward
#print axioms clause_exact
#print axioms clause_hit_exact
#print axioms raw_global_cover
#print axioms global_sat_exact
#print axioms cap_exact
end NativeGrammar1129
