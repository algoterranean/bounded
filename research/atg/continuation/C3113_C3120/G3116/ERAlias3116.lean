import ProofAlias3111
namespace G3116
open ATG.PaperII Root3111

def Bounded (F:CNF) (n:Nat):Prop := ∀ c∈F,∀ l∈c,l.zeroBasedName<n

def defs (n:Nat)(p q:Literal):CNF :=
  [[⟨n,false⟩,p],[⟨n,false⟩,q],[⟨n,true⟩,neg p,neg q]]

theorem weaken_sat (a:Word)(C D:Clause)(hc:SatClause a C)
    (h:∀ l∈C,l∈D):SatClause a D := by
  obtain ⟨l,hl,ht⟩:=hc
  exact ⟨l,h l hl,ht⟩

theorem resolve_sat (a:Word)(C D E:Clause)(p:Literal)
    (hp:p.zeroBasedName<a.length)
    (hc:SatClause a C)(hd:SatClause a D)
    (hC:∀ l∈C,l≠p→l∈E)
    (hD:∀ l∈D,l≠neg p→l∈E):SatClause a E := by
  obtain ⟨l,hl,ht⟩:=hc
  by_cases h:l=p
  · subst l
    obtain ⟨k,hk,hu⟩:=hd
    have hn:k≠neg p:=by
      intro he;subst k
      have hf:litTrue a p=false:=(neg_true_iff a p hp).mp hu
      simp_all
    exact ⟨k,hD k hk hn,hu⟩
  · exact ⟨l,hC l hl h,ht⟩

theorem defs_bounded (n:Nat)(p q:Literal)(hp:p.zeroBasedName<n)(hq:q.zeroBasedName<n):
    Bounded (defs n p q) (n+1) := by
  intro c hc l hl
  simp only [defs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl|rfl|rfl <;> (try simp [neg]) <;> omega

theorem extension_body (F:CNF)(n:Nat)(a:Word)(p q:Literal)
    (ha:a.length=n)(hb:Bounded F n)
    (hF:Selector.bodyTrue F a)(hp:p.zeroBasedName<n)(hq:q.zeroBasedName<n):
    Selector.bodyTrue (F++defs n p q) (a++[litTrue a p && litTrue a q]) := by
  let b:=litTrue a p && litTrue a q
  have keep (l:Literal)(hl:l.zeroBasedName<n):
      litTrue (a++[b]) l=litTrue a l := by
    have hh:l.zeroBasedName<a.length:=by omega
    simp [litTrue,List.getElem?_append_left hh]
  have hp':p.zeroBasedName<a.length:=by omega
  have hq':q.zeroBasedName<a.length:=by omega
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨l,hl,ht⟩:=hF c hc
    exact ⟨l,hl,(keep l (hb c hc l hl)).trans ht⟩
  · simp only [defs,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl
    · cases hx:litTrue a p with
      | false =>
        refine ⟨⟨n,false⟩,by simp,?_⟩
        simp [litTrue,←ha,b,hx]
      | true => exact ⟨p,by simp,by simpa [b,hx] using (keep p hp).trans hx⟩
    · cases hy:litTrue a q with
      | false =>
        refine ⟨⟨n,false⟩,by simp,?_⟩
        simp [litTrue,←ha,b,hy]
      | true => exact ⟨q,by simp,by simpa [b,hy] using (keep q hq).trans hy⟩
    · cases hx:litTrue a p with
      | false =>
        exact ⟨neg p,by simp,by simpa [b,hx] using (keep (neg p) hp).trans ((neg_true_iff a p hp').mpr hx)⟩
      | true =>
        cases hy:litTrue a q with
        | false =>
          exact ⟨neg q,by simp,by simpa [b,hx,hy] using (keep (neg q) hq).trans ((neg_true_iff a q hq').mpr hy)⟩
        | true =>
          refine ⟨⟨n,true⟩,by simp,?_⟩
          simp [litTrue,←ha,b,hx,hy]

/-- Clause-set membership abstraction of the actual native ER checker
    (fresh signed AND definitions, resolution, weakening, tautology).
    Parser/index correctness external; these are the exact rule guards
    needed for soundness. -/
inductive ERRefute : CNF→Nat→Prop
  | empty {F:CNF}{n:Nat} (h:[]∈F):ERRefute F n
  | ext {F:CNF}{n:Nat}(p q:Literal)
      (hp:p.zeroBasedName<n)(hq:q.zeroBasedName<n)
      (next:ERRefute (F++defs n p q) (n+1)):ERRefute F n
  | resolve {F:CNF}{n:Nat}(C D E:Clause)(p:Literal)
      (hc:C∈F)(hd:D∈F)(hp:p.zeroBasedName<n)
      (hC:∀ l∈C,l≠p→l∈E)(hD:∀ l∈D,l≠neg p→l∈E)
      (hE:∀ l∈E,l.zeroBasedName<n)
      (next:ERRefute (F++[E]) n):ERRefute F n
  | weaken {F:CNF}{n:Nat}(C D:Clause)(hc:C∈F)
      (h:∀ l∈C,l∈D)(hD:∀ l∈D,l.zeroBasedName<n)
      (next:ERRefute (F++[D]) n):ERRefute F n
  | taut {F:CNF}{n:Nat}(C:Clause)(p:Literal)(hp:p∈C)(hn:neg p∈C)
      (hC:∀ l∈C,l.zeroBasedName<n)
      (next:ERRefute (F++[C]) n):ERRefute F n

theorem append_body (F:CNF)(C:Clause)(a:Word)
    (hF:Selector.bodyTrue F a)(hc:SatClause a C):Selector.bodyTrue (F++[C]) a := by
  intro c h;rcases List.mem_append.mp h with h|h
  · exact hF c h
  · simp at h;subst c;exact hc

theorem append_bounded (F:CNF)(C:Clause)(n:Nat)
    (hb:Bounded F n)(hc:∀ l∈C,l.zeroBasedName<n):Bounded (F++[C]) n := by
  intro c h l hl;rcases List.mem_append.mp h with h|h
  · exact hb c h l hl
  · simp at h;subst c;exact hc l hl

theorem er_refute_sound {F:CNF}{n:Nat}(r:ERRefute F n)
    (a:Word)(ha:a.length=n)(hb:Bounded F n)(hs:Selector.bodyTrue F a):False := by
  induction r generalizing a with
  | empty h =>
    obtain ⟨l,hl,_⟩:=hs [] h
    exact List.not_mem_nil hl
  | ext p q hp hq next ih =>
    apply ih (a++[litTrue a p && litTrue a q]) (by simp [ha]) _ (extension_body _ _ a p q ha hb hs hp hq)
    intro c hc l hl;rcases List.mem_append.mp hc with hc|hc
    · exact Nat.lt_succ_of_lt (hb c hc l hl)
    · exact defs_bounded _ p q hp hq c hc l hl
  | resolve C D E p hc hd hp hC hD hE next ih =>
    exact ih a ha (append_bounded _ _ _ hb hE)
      (append_body _ _ _ hs (resolve_sat a C D E p (by omega) (hs C hc) (hs D hd) hC hD))
  | weaken C D hc h hD next ih =>
    exact ih a ha (append_bounded _ _ _ hb hD) (append_body _ _ _ hs (weaken_sat a C D (hs C hc) h))
  | taut C p hp hn hC next ih =>
    exact ih a ha (append_bounded _ _ _ hb hC)
      (append_body _ _ _ hs (header_tautology _ _ p hp hn (by simpa [ha] using hC p hp)))

def obligation (F:CNF)(C:Clause):CNF := F++C.map (fun l=>[neg l])

/-- A checked ER refutation of actual retained CNF plus negated deleted
    literals proves that clause for every full-width retained assignment. -/
theorem er_entails (F:CNF)(C:Clause)(n:Nat)(a:Word)
    (ha:n≤a.length)(hb:Bounded (obligation F C) n)
    (hF:Selector.bodyTrue F a)(r:ERRefute (obligation F C) n):
    SatClause a C := by
  classical
  by_cases h:SatClause a C
  · exact h
  · exfalso
    apply er_refute_sound r (a.take n) (by simp [ha]) hb
    intro c hc
    unfold obligation at hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨l,hl,ht⟩:=hF c hc
      exact ⟨l,hl,(Selector.lit_take (hb c (by simp [obligation,hc]) l hl)).trans ht⟩
    · obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hc
      have hn : l.zeroBasedName<n := hb [neg l] (by unfold obligation; exact List.mem_append_right _ hc) (neg l) (by simp)
      have hf : litTrue a l=false := by
        cases he:litTrue a l
        · rfl
        · exact False.elim (h ⟨l,hl,he⟩)
      exact ⟨neg l,by simp,(Selector.lit_take (show (neg l).zeroBasedName<n from hn)).trans
        ((neg_true_iff a l (by omega)).mpr hf)⟩

/-- Exact physical formula validation: all deleted clauses independently
    ER-refute their negation from the retained base. Proof extension bits
    are NOT extra physical witness coordinates. -/
theorem physical_er_sound (F E:CNF)(a:Word)
    (ha:a.length=formulaWidth E)(hF:Selector.bodyTrue F a)
    (cover:∀ c∈E,c∈F ∨ (∃ l∈c,neg l∈c) ∨
      ∃ n,n≤a.length∧Bounded (obligation F c) n∧ERRefute (obligation F c) n):
    RawParser.verify (encodeCNF E) (a++[true])=true := by
  apply (RawParser.verify_iff _ _).mpr
  refine ⟨_,rfl,_,rfl,(Selector.semantic_iff _ _).mpr ⟨ha,?_⟩⟩
  intro c hc
  rcases cover c hc with hc|⟨l,hl,hn⟩|⟨n,hn,hb,hr⟩
  · exact hF c hc
  · exact header_tautology _ _ l hl hn (ha.symm ▸ Selector.literal_lt_width hc hl)
  · exact er_entails F c n a hn hb hF hr

#print axioms er_entails
#print axioms physical_er_sound
#print axioms resolve_sat
#print axioms extension_body
#print axioms er_refute_sound
end G3116
