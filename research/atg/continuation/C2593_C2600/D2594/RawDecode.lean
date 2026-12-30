import NativeDense
namespace D2594
open NativeERSound2537

def literalTokens (p:Lit):List Nat:=(if p.2 then 2 else 3)::List.replicate p.1 4++[5]
def clauseTokens (C:Clause):List Nat:=C.flatMap literalTokens++[1]
def formulaTokens (db:List Clause):List Nat:=db.flatMap (fun c=>0::clauseTokens c)

theorem name_exact {ts tail:List Nat}{k name:Nat}
    (h:readName ts k=some (name,tail)):
  k≤name ∧ 0<name ∧ ts=List.replicate (name-k) 4++[5]++tail:=by
  induction ts generalizing k with
  | nil=>simp [readName] at h
  | cons t ts ih=>
    by_cases h4:t=4
    · subst t
      have hh:readName ts (k+1)=some (name,tail):=by simpa [readName] using h
      obtain ⟨hk,hp,he⟩:=ih hh
      refine ⟨by omega,hp,?_⟩
      rw [he,show name-k=(name-(k+1))+1 by omega,List.replicate_succ]
      rfl
    · by_cases h5:t=5
      · subst t
        simp [readName] at h
        obtain ⟨hk,hn,he⟩:=h
        subst name;subst ts
        simp [hk]
      · have hh:readName (t::ts) k=none:=by
          unfold readName
          split <;>simp_all
        rw [hh] at h;contradiction

theorem clause_exact {fuel:Nat}{ts tail:List Nat}{C:Clause}
    (h:rawClause fuel ts=some (C,tail)):
  ts=clauseTokens C++tail ∧ (∀ p∈C,0<p.1):=by
  induction fuel generalizing ts C tail with
  | zero=>simp [rawClause] at h
  | succ fuel ih=>
    cases ts with
    | nil=>simp [rawClause] at h
    | cons t ts=>
      by_cases ht:t=1
      · subst t
        simp [rawClause] at h
        obtain ⟨hC,ht⟩:=h
        subst C;subst ts;simp [clauseTokens]
      · by_cases hs:t=2 ∨ t=3
        · have h0:rawClause (fuel+1) (t::ts)=
              (do let (name,tl)←readName ts 0
                  let (c,tl)←rawClause fuel tl
                  some ((name,t=2)::c,tl)):=by
            rcases hs with rfl|rfl <;>rfl
          rw [h0] at h
          cases hn:readName ts 0 with
          | none=>simp [hn] at h
          | some p=>
            obtain ⟨name,tl⟩:=p
            cases hc:rawClause fuel tl with
            | none=>simp [hn,hc] at h
            | some x=>
              obtain ⟨c,tl2⟩:=x
              simp [hn,hc] at h
              obtain ⟨rfl,rfl⟩:=h
              obtain ⟨_,hname,hTs⟩:=name_exact hn
              obtain ⟨hTl,hPos⟩:=ih hc
              refine ⟨?_,?_⟩
              · rw [hTs,hTl]
                rcases hs with rfl|rfl <;> simp [literalTokens,clauseTokens,List.append_assoc]
              · intro p hp
                rcases List.mem_cons.mp hp with rfl|hp
                · exact hname
                · exact hPos p hp
        · have hh:rawClause (fuel+1) (t::ts)=none:=by
            unfold rawClause
            split <;>simp_all
          rw [hh] at h;contradiction

theorem formula_exact {fuel:Nat}{ts:List Nat}{db:List Clause}
    (h:rawFormula fuel ts=some db):
  ts=formulaTokens db ∧ (∀ C∈db,∀ p∈C,0<p.1):=by
  induction fuel generalizing ts db with
  | zero=>
    cases ts with
    | nil=>simp [rawFormula] at h;subst db;simp [formulaTokens]
    | cons t ts=>simp [rawFormula] at h
  | succ fuel ih=>
    cases ts with
    | nil=>simp [rawFormula] at h;subst db;simp [formulaTokens]
    | cons t ts=>
      by_cases ht:t=0
      · subst t
        cases hc:rawClause (fuel+1) ts with
        | none=>simp [rawFormula,hc] at h
        | some p=>
          obtain ⟨c,tl⟩:=p
          cases hr:rawFormula fuel tl with
          | none=>simp [rawFormula,hc,hr] at h
          | some r=>
            simp [rawFormula,hc,hr] at h;subst db
            obtain ⟨hc1,hc2⟩:=clause_exact hc
            obtain ⟨hr1,hr2⟩:=ih hr
            refine ⟨?_,?_⟩
            · simp [formulaTokens,hc1,hr1]
            · intro C hC p hp
              rcases List.mem_cons.mp hC with rfl|hC
              · exact hc2 _ hp
              · exact hr2 _ hC _ hp
      · have hn:rawFormula (fuel+1) (t::ts)=none:=by
          unfold rawFormula;split <;>simp_all
        rw [hn] at h;contradiction

theorem native_parse_tokens {raw:Word}{db:List Clause}(h:parseRaw raw=some db):
  ∃ payload,unmark raw=some payload ∧ tokens payload=some (formulaTokens db) ∧
    ∀ C∈db,∀ p∈C,0<p.1:=by
  unfold parseRaw at h
  cases hu:unmark raw with
  | none=>simp [hu] at h
  | some payload=>
    cases ht:tokens payload with
    | none=>simp [hu,ht] at h
    | some ts=>
      simp [hu,ht] at h
      obtain ⟨he,hpos⟩:=formula_exact h
      exact ⟨payload,rfl,he ▸ ht,hpos⟩

#print axioms name_exact
#print axioms clause_exact
#print axioms formula_exact
#print axioms native_parse_tokens
end D2594
