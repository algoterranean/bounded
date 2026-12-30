import PaperII
namespace Root3111
open ATG.PaperII
abbrev Clause := List Literal

def neg (l:Literal):Literal := ⟨l.zeroBasedName,!l.positive⟩
def Assigned (a:Word) (S:Clause):Prop := ∀ l∈S, litTrue a l=true
def SatClause (a:Word) (C:Clause):Prop := ∃ l∈C, litTrue a l=true

/-- Only defined assignment coordinates are used in a certificate. -/
theorem neg_true_iff (a:Word) (l:Literal) (h:l.zeroBasedName<a.length):
    litTrue a (neg l)=true ↔ litTrue a l=false := by
  cases l with
  | mk n s =>
    simp only [neg,litTrue,List.getElem?_eq_getElem h]
    cases s <;> cases hq:a[n] <;> simp_all

/-- A single checked unit-propagation step is sound under the actual
    historical valuation, with every other literal explicitly falsified. -/
theorem unit_sound (a:Word)(S C:Clause)(u:Literal)
    (hS:Assigned a S) (hC:SatClause a C) (_hu:u∈C)
    (hb:∀ l∈C,l.zeroBasedName<a.length)
    (hunit:∀ l∈C,l≠u→neg l∈S):litTrue a u=true := by
  obtain ⟨l,hl,ht⟩:=hC
  by_cases he:l=u
  · simpa [he] using ht
  · have hneg:=hS _ (hunit l hl he)
    have hf:litTrue a l=false := (neg_true_iff a l (hb l hl)).mp hneg
    rw [hf] at ht; contradiction

/-- Explicit conflict in a clause under the propagated literals. -/
theorem conflict_sound (a:Word)(S C:Clause)
    (hS:Assigned a S)(hC:SatClause a C)
    (hb:∀ l∈C,l.zeroBasedName<a.length) (hconf:∀ l∈C,neg l∈S):False := by
  obtain ⟨l,hl,ht⟩:=hC
  have hf:litTrue a l=false := (neg_true_iff a l (hb l hl)).mp (hS _ (hconf l hl))
  simp [hf] at ht

/-- A checked sequence of actual database unit clauses, ending in a
    database conflict, is the finite certificate relation. -/
inductive Refute (F:CNF):Clause→Prop where
  | conflict (S C:Clause) (hc:C∈F)(h:∀ l∈C,neg l∈S):Refute F S
  | unit (S C:Clause)(u:Literal)(hc:C∈F)(hu:u∈C)
    (h:∀ l∈C,l≠u→neg l∈S)(next:Refute F (u::S)):Refute F S
  | opposite (S:Clause)(l:Literal)(hi:l∈S)(hj:neg l∈S):Refute F S

theorem refute_sound (a:Word)(F:CNF)(S:Clause)
    (hF:Selector.bodyTrue F a) (hb:∀ c∈F,∀ l∈c,l.zeroBasedName<a.length)
    (hs:∀ l∈S,l.zeroBasedName<a.length)(hS:Assigned a S)(hr:Refute F S):False := by
  induction hr with
  | conflict s c hc h => exact conflict_sound a s c hS (hF c hc) (hb c hc) h
  | unit s c u hc hu h next ih =>
    apply ih
    · intro l hl; rcases List.mem_cons.mp hl with rfl|hl
      · exact hb c hc _ hu
      · exact hs l hl
    · intro l hl; rcases List.mem_cons.mp hl with rfl|hl
      · exact unit_sound a s c _ hS (hF c hc) hu (hb c hc) h
      · exact hS l hl
  | opposite s l hi hj =>
    have hf := (neg_true_iff a l (hs l hi)).mp (hS (neg l) hj)
    have ht:=hS l hi
    simp [hf] at ht

/-- RUP derives an actual clause, not a new satisfiability assumption. -/
theorem rup_sound (a:Word)(F:CNF)(C:Clause)
    (hF:Selector.bodyTrue F a)(hb:∀ c∈F,∀ l∈c,l.zeroBasedName<a.length)
    (hc:∀ l∈C,l.zeroBasedName<a.length)(hr:Refute F (C.map neg)):SatClause a C := by
  classical
  by_cases hn:SatClause a C
  · exact hn
  · exfalso
    apply refute_sound a F (C.map neg) hF hb ?_ ?_ hr
    · intro l hl; obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hl
      exact hc k hk
    · intro l hl; obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hl
      apply (neg_true_iff a k (hc k hk)).mpr
      cases h:litTrue a k
      · rfl
      · exact False.elim (hn ⟨k,hk,h⟩)

/-- Any chain of RUP lemmas preserves every assignment of the base CNF. -/
inductive Derive (F:CNF):CNF→Prop where
  | nil:Derive F []
  | cons (D:CNF)(C:Clause)(old:Derive F D)(rup:Refute (F++D) (C.map neg)):Derive F (D++[C])

theorem derive_sound (a:Word)(F D:CNF)(hF:Selector.bodyTrue F a)
    (hb:∀ c∈F++D,∀ l∈c,l.zeroBasedName<a.length)(hd:Derive F D):Selector.bodyTrue (F++D) a := by
  induction hd with
  | nil => simpa using hF
  | cons d c old hr ih =>
    have hb' : ∀ c'∈F++d,∀ l∈c',l.zeroBasedName<a.length := by
      intro c' hc' l hl; apply hb c' ?_ l hl
      simpa [List.append_assoc] using List.mem_append_left [c] hc'
    have hOld:=ih hb'
    have hC:SatClause a c := rup_sound a (F++d) c hOld hb' (hb c (by simp)) hr
    intro c' hc'; rw [←List.append_assoc] at hc'
    rcases List.mem_append.mp hc' with hh|hh
    · exact hOld c' hh
    · simp at hh; subst c'; exact hC

/-- A literal header clause containing both signs is automatically true
    at every assignment of its actually present variable. -/
theorem header_tautology (a:Word)(C:Clause)(l:Literal)
    (hl:l∈C)(hn:neg l∈C)(hb:l.zeroBasedName<a.length):SatClause a C := by
  cases h:litTrue a l
  · exact ⟨neg l,hn,(neg_true_iff a l hb).mpr h⟩
  · exact ⟨l,hl,h⟩

/-- A proof-bearing physical CNF: all actual clauses are covered by
    retained base, checked RUP consequences, or literal tautological headers.
    Every full-width extension satisfying the base satisfies the exact raw. -/
theorem physical_extension_sound (a:Word)(F D E:CNF)
    (hlen:a.length=formulaWidth E)
    (hF:Selector.bodyTrue F a)
    (hb:∀ c∈F++D,∀ l∈c,l.zeroBasedName<a.length)
    (hd:Derive F D)
    (cover:∀ c∈E,c∈F++D∨∃ l∈c,neg l∈c):
    semanticVerify E a=true := by
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨hlen,?_⟩
  have h:=derive_sound a F D hF hb hd
  intro c hc
  rcases cover c hc with hcd|⟨l,hl,hn⟩
  · exact h c hcd
  · exact header_tautology a c l hl hn (hlen.symm ▸ Selector.literal_lt_width hc hl)

/-- Restriction requiring literal base inclusion, not just equisatisfiability. -/
theorem physical_extension_project (a:Word)(F E:CNF)
    (hsub:∀ c∈F,c∈E)(ha:semanticVerify E a=true):
    semanticVerify F (a.take (formulaWidth F))=true := by
  obtain ⟨hlen,hbody⟩:=(Selector.semantic_iff _ _).mp ha
  apply Selector.restrict_verifies F a
  · rw [hlen]
    apply Selector.width_le
    intro c hc l hl
    exact Selector.literal_lt_width (hsub c hc) hl
  · intro c hc; exact hbody c (hsub c hc)

/-- The same checked proof-bearing lift applies to the original marked
    raw-verifier relation, not merely a replacement abstract SAT predicate. -/
theorem marked_physical_extension (a:Word)(F D E:CNF)
    (hlen:a.length=formulaWidth E)
    (hF:Selector.bodyTrue F a)
    (hb:∀ c∈F++D,∀ l∈c,l.zeroBasedName<a.length)
    (hd:Derive F D)
    (cover:∀ c∈E,c∈F++D∨∃ l∈c,neg l∈c):
    markedVerifierGraph (encodeCNF E) (a++[true]) := by
  exact ⟨a,rfl,E,rfl,physical_extension_sound a F D E hlen hF hb hd cover⟩

#print axioms neg_true_iff
#print axioms unit_sound
#print axioms conflict_sound
#print axioms refute_sound
#print axioms rup_sound
#print axioms derive_sound
#print axioms header_tautology
#print axioms physical_extension_sound
#print axioms physical_extension_project
#print axioms marked_physical_extension
end Root3111
