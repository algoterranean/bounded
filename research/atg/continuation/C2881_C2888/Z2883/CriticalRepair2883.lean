import PaperIPrefixCNF
namespace Z2883
open ATG.PaperII PaperI.PrefixCNF

-- Exact semantics of deleting a designated literal clause, with ambient
-- unsatisfiability of original formula: each model of repair falsifies
-- exactly the deleted clause, not merely an arbitrary different clause.
theorem critical_iff (f g:CNF)(c:List Literal)(a:Nat→Bool)
    (hu:¬CNFSat a (f++[c]++g)):
    CNFSat a (f++g)↔CNFSat a f∧CNFSat a g∧¬ClauseSat a c:=by
  rw [cnf_append]
  constructor
  · rintro ⟨hf,hg⟩
    refine ⟨hf,hg,?_⟩
    intro hc
    apply hu
    rw [cnf_append,cnf_append]
    refine ⟨⟨hf,?_⟩,hg⟩
    intro d hd
    simp at hd
    subst d
    exact hc
  · rintro ⟨hf,hg,_⟩
    exact ⟨hf,hg⟩

-- Private padding of a binary clause to two strict-three clauses.
def pad (c:List Literal)(v:Nat):CNF:=[pos v::c,neg v::c]
theorem pad_equiv (c:List Literal)(v:Nat)(a:Nat→Bool):
    CNFSat a (pad c v)↔ClauseSat a c:=by
  simp only [pad,CNFSat,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    have hp:=h (pos v::c) (Or.inl rfl)
    have hn:=h (neg v::c) (Or.inr rfl)
    rw [clause_cons] at hp hn
    cases hv:a v
    · simpa [LTrue,pos,hv] using hp
    · simpa [LTrue,neg,hv] using hn
  · intro h d hd
    rcases hd with hd|hd
    · subst d;exact (clause_cons _ _ _).mpr (Or.inr h)
    · subst d;exact (clause_cons _ _ _).mpr (Or.inr h)

theorem pad_positive_retained (c:List Literal)(v:Nat)(a:Nat→Bool)
    (h:¬ClauseSat a c):
    ClauseSat a (pos v::c)↔a v=true:=by
  simp [clause_cons,LTrue,pos,h]
theorem pad_negative_retained (c:List Literal)(v:Nat)(a:Nat→Bool)
    (h:¬ClauseSat a c):
    ClauseSat a (neg v::c)↔a v=false:=by
  simp [clause_cons,LTrue,neg,h]

-- Selected block local truth, no polynomial algebra or assumption about
-- witness generation. Here s is fixed true; xs are actual data literal
-- truth values. Deleting A, B or one D is equivalent to the stated
-- local bit pattern. The inactive copied blocks retain free guards.
def A (t:Bool)(xs:List Bool):Bool:= !t || xs.any id
def B (s t:Bool):Bool:= !s || t
def D (s:Bool)(xs:List Bool):Bool:= xs.all (fun l=> !s || !l)

theorem erase_A (t:Bool)(xs:List Bool):
    B true t && D true xs=true ↔ t=true ∧ xs.any id=false:=by
  simp [B,D,List.all_eq_true,List.any_eq_false]
theorem erase_B (t:Bool)(xs:List Bool):
    A t xs && D true xs=true ↔ t=false ∧ xs.any id=false:=by
  cases t <;> simp [A,D,List.all_eq_true,List.any_eq_false]
theorem erase_D (t l:Bool)(rest:List Bool):
    A t (l::rest) && B true t && D true rest=true ↔
      t=true ∧ l=true ∧ rest.any id=false:=by
  cases t <;> cases l <;> simp [A,B,D,List.all_eq_true,List.any_eq_false]

#print axioms critical_iff
#print axioms pad_equiv
#print axioms pad_positive_retained
#print axioms pad_negative_retained
#print axioms erase_A
#print axioms erase_B
#print axioms erase_D
end Z2883
