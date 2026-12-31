import PaperII

/-! Exact literal Horn-deletion backdoors on the actual archived raw
CNF and physical valuation grammar, not a separate SAT encoding. -/
namespace ATG.R3469
open ATG.PaperII

abbrev Assignment := Nat→Bool
def trueLit (u : Assignment) (l : Literal) : Prop :=
  u l.zeroBasedName = l.positive
def sat (f : CNF) (u : Assignment) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, trueLit u l

def extend (B : List Nat) (σ τ : Assignment) : Assignment :=
  fun i => if i ∈ B then σ i else τ i
def forcedTrue (B : List Nat) (σ : Assignment) (l : Literal) : Bool :=
  (B.contains l.zeroBasedName) && (σ l.zeroBasedName == l.positive)

def restriction (B : List Nat) (σ : Assignment) (f : CNF) : CNF :=
  f.filterMap fun c =>
    if c.any (forcedTrue B σ) then none
    else some (c.filter fun l=> !(B.contains l.zeroBasedName))

theorem forcedTrue_iff (B : List Nat) (σ : Assignment) (l : Literal) :
    forcedTrue B σ l=true ↔ l.zeroBasedName ∈ B ∧ trueLit σ l := by
  simp [forcedTrue,trueLit]

theorem restriction_member (B : List Nat) (σ : Assignment) (f : CNF)
    (c' : List Literal) :
    c' ∈ restriction B σ f ↔ ∃ c ∈ f, (c.any (forcedTrue B σ)=false) ∧
      c'=c.filter (fun l=> !(B.contains l.zeroBasedName)) := by
  simp only [restriction,List.mem_filterMap]
  constructor
  · rintro ⟨c,hc,hs⟩
    by_cases h:c.any (forcedTrue B σ)=true
    · simp [h] at hs
    · have hn : c.any (forcedTrue B σ)=false := by cases hh:c.any (forcedTrue B σ) <;> simp_all
      exact ⟨c,hc,hn,by simpa [hn] using hs.symm⟩
  · rintro ⟨c,hc,hn,rfl⟩
    exact ⟨c,hc,by simp [hn]⟩

theorem restriction_correct (B : List Nat) (σ τ : Assignment) (f : CNF) :
    sat f (extend B σ τ) ↔ sat (restriction B σ f) τ := by
  constructor
  · intro h c' hc'
    obtain ⟨c,hc,hn,rfl⟩ := (restriction_member B σ f c').mp hc'
    obtain ⟨l,hl,ht⟩ := h c hc
    have hnot : l.zeroBasedName ∉ B := by
      intro hm
      have hσ : trueLit σ l := by simpa [trueLit,extend,hm] using ht
      have hhit : c.any (forcedTrue B σ)=true :=
        List.any_eq_true.mpr ⟨l,hl,(forcedTrue_iff B σ l).mpr ⟨hm,hσ⟩⟩
      rw [hn] at hhit
      contradiction
    exact ⟨l,by simp [hl,hnot],by simpa [trueLit,extend,hnot] using ht⟩
  · intro h c hc
    by_cases ht:c.any (forcedTrue B σ)=true
    · obtain ⟨l,hl,htrue⟩:=List.any_eq_true.mp ht
      obtain ⟨hm,hσ⟩:=(forcedTrue_iff B σ l).mp htrue
      exact ⟨l,hl,by simpa [trueLit,extend,hm] using hσ⟩
    · have hn : c.any (forcedTrue B σ)=false := by cases hh:c.any (forcedTrue B σ) <;> simp_all
      let c':=c.filter (fun l=> !(B.contains l.zeroBasedName))
      have hmem : c' ∈ restriction B σ f :=
        (restriction_member B σ f c').mpr ⟨c,hc,hn,rfl⟩
      obtain ⟨l,hl,hτ⟩:=h c' hmem
      have hh : l∈c ∧ l.zeroBasedName∉B := by simpa [c'] using hl
      exact ⟨l,hh.1,by simpa [trueLit,extend,hh.2] using hτ⟩

-- Duplicate positive literals with the same name are harmless; Horn
-- means at most one distinct positive name in any clause.
def deletionHorn (B : List Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, ∀ m ∈ c, l.positive=true → m.positive=true →
    l.zeroBasedName ∉ B → m.zeroBasedName ∉ B →
    l.zeroBasedName=m.zeroBasedName

theorem restriction_horn (B : List Nat) (σ : Assignment) (f : CNF)
    (h : deletionHorn B f) : deletionHorn [] (restriction B σ f) := by
  intro c' hc' l hl m hm hp hq _ _
  obtain ⟨c,hc,_,rfl⟩:=(restriction_member B σ f c').mp hc'
  have hl' : l∈c ∧ l.zeroBasedName∉B := by simpa using hl
  have hm' : m∈c ∧ m.zeroBasedName∉B := by simpa using hm
  exact h c hc l hl'.1 m hm'.1 hp hq hl'.2 hm'.2

def positiveNames (c : List Literal) : List Nat :=
  (c.filter fun l=>l.positive).map Literal.zeroBasedName

def clauseEdges (c : List Literal) : List (Nat×Nat) :=
  (positiveNames c).flatMap (fun a=>
    ((positiveNames c).filter fun b=> b != a).map (fun b=>(a,b)))

def conflictEdges (f : CNF) : List (Nat×Nat) := f.flatMap clauseEdges
def covers (B : List Nat) (E : List (Nat×Nat)) : Prop :=
  ∀ e ∈ E, e.1 ∈ B ∨ e.2 ∈ B

theorem positive_member (c : List Literal) (a : Nat) :
    a ∈ positiveNames c ↔ ∃ l ∈ c, l.positive=true ∧ l.zeroBasedName=a := by
  simp [positiveNames,List.mem_map,List.mem_filter,and_assoc]

theorem edge_member (f : CNF) (a b : Nat) :
    (a,b) ∈ conflictEdges f ↔
      ∃ c ∈ f, a ∈ positiveNames c ∧ b ∈ positiveNames c ∧ b≠a := by
  simp [conflictEdges,clauseEdges,List.mem_flatMap,List.mem_map,List.mem_filter, and_assoc]
  constructor
  · rintro ⟨c,hc,a',ha,b',hb,hn,rfl,rfl⟩
    exact ⟨c,hc,ha,hb,hn⟩
  · rintro ⟨c,hc,ha,hb,hn⟩
    exact ⟨c,hc,a,ha,b,hb,hn,rfl,rfl⟩

theorem cover_iff_deletionHorn (B : List Nat) (f : CNF) :
    covers B (conflictEdges f) ↔ deletionHorn B f := by
  constructor
  · intro h c hc l hl m hm hp hq hL hM
    by_cases he:l.zeroBasedName=m.zeroBasedName
    · exact he
    · have he' : (l.zeroBasedName,m.zeroBasedName)∈conflictEdges f :=
        (edge_member f _ _).mpr ⟨c,hc,
          (positive_member c _).mpr ⟨l,hl,hp,rfl⟩,
          (positive_member c _).mpr ⟨m,hm,hq,rfl⟩,Ne.symm he⟩
      exact False.elim ((h _ he').elim hL hM)
  · intro h e he
    rcases e with ⟨a,b⟩
    obtain ⟨c,hc,ha,hb,hn⟩:=(edge_member f a b).mp he
    obtain ⟨l,hl,hp,hle⟩:=(positive_member c a).mp ha
    obtain ⟨m,hm,hq,hme⟩:=(positive_member c b).mp hb
    by_cases hA:a∈B
    · exact Or.inl hA
    · by_cases hB:b∈B
      · exact Or.inr hB
      · have heq := h c hc l hl m hm hp hq (by simpa [hle] using hA)
          (by simpa [hme] using hB)
        exact False.elim (hn (by simpa [hle,hme] using heq.symm))

-- Every uncovered conflict gives the *actual* required two-way branch
-- for an extension of the current deletion set.
theorem uncovered_branch {B C : List Nat} {E : List (Nat×Nat)} {a b : Nat}
    (h:(a,b)∈E) (ha:a∉B) (hb:b∉B)
    (hc:covers (B++C) E) : a∈C ∨ b∈C := by
  have hh:=hc _ h
  simp [ha,hb] at hh
  exact hh


-- Actual bounded-depth two-branch cover search on the positive-conflict
-- edge list; choosing a name physically removes each incident edge.
def removeHit (a : Nat) (E : List (Nat×Nat)) : List (Nat×Nat) :=
  E.filter fun e => (e.1 != a) && (e.2 != a)

theorem removeHit_mem (a : Nat) (E : List (Nat×Nat)) (e : Nat×Nat) :
    e ∈ removeHit a E ↔ e∈E ∧ e.1≠a ∧ e.2≠a := by
  simp [removeHit,List.mem_filter, and_assoc]

def coverSearch : Nat → List (Nat×Nat) → Option (List Nat)
  | _, [] => some []
  | 0, _::_ => none
  | k+1, (a,b)::es =>
    match coverSearch k (removeHit a ((a,b)::es)) with
    | some C => some (a::C)
    | none =>
      match coverSearch k (removeHit b ((a,b)::es)) with
      | some C => some (b::C)
      | none => none

theorem add_hit_cover {a : Nat} {C : List Nat} {E : List (Nat×Nat)}
    (h : covers C (removeHit a E)) : covers (a::C) E := by
  intro e he
  by_cases h1 : e.1=a
  · exact Or.inl (by simp [h1])
  · by_cases h2 : e.2=a
    · exact Or.inr (by simp [h2])
    · have hh := h _ ((removeHit_mem a E e).mpr ⟨he,h1,h2⟩)
      exact hh.elim (fun hl=>Or.inl (by simp [hl])) (fun hr=>Or.inr (by simp [hr]))

theorem erase_hit_cover {a : Nat} {C : List Nat} {E : List (Nat×Nat)}
    (h : covers C E) : covers (C.erase a) (removeHit a E) := by
  intro e he
  obtain ⟨he',ha,hb⟩ := (removeHit_mem a E e).mp he
  exact (h e he').elim
    (fun hm=>Or.inl ((List.mem_erase_of_ne ha).mpr hm))
    (fun hm=>Or.inr ((List.mem_erase_of_ne hb).mpr hm))

theorem coverSearch_sound (k : Nat) (E : List (Nat×Nat)) (C : List Nat)
    (h : coverSearch k E=some C) : covers C E ∧ C.length≤k := by
  induction k generalizing E C with
  | zero =>
    cases E with
    | nil =>
      simp [coverSearch] at h
      subst C; simp [covers]
    | cons e es => simp [coverSearch] at h
  | succ k ih =>
    cases E with
    | nil =>
      simp [coverSearch] at h
      subst C; simp [covers]
    | cons e es =>
      rcases e with ⟨a,b⟩
      simp only [coverSearch] at h
      split at h
      · rename_i C' hca
        simp at h; subst C
        obtain ⟨hh,hlen⟩:=ih _ _ hca
        exact ⟨add_hit_cover hh,by simp; omega⟩
      · rename_i hna
        split at h
        · rename_i C' hcb
          simp at h; subst C
          obtain ⟨hh,hlen⟩:=ih _ _ hcb
          exact ⟨add_hit_cover hh,by simp; omega⟩
        · contradiction

theorem coverSearch_complete (k : Nat) (E : List (Nat×Nat)) (C : List Nat)
    (hc : covers C E) (hl : C.length≤k) :
    ∃ B, coverSearch k E=some B := by
  induction k generalizing E C with
  | zero =>
    have he : C=[] := by cases C <;> simp_all
    subst C
    cases E with
    | nil => exact ⟨[],rfl⟩
    | cons e es =>
      have hh:=hc e (by simp)
      simp at hh
  | succ k ih =>
    cases E with
    | nil => exact ⟨[],rfl⟩
    | cons e es =>
      rcases e with ⟨a,b⟩
      rcases hc (a,b) (by simp) with ha|hb
      · have hlen : (C.erase a).length≤k := by
          rw [List.length_erase_of_mem ha]; omega
        obtain ⟨D,hD⟩:=ih _ _ (erase_hit_cover (a:=a) hc) hlen
        exact ⟨a::D,by simp [coverSearch,hD]⟩
      · have hlen : (C.erase b).length≤k := by
          rw [List.length_erase_of_mem hb]; omega
        obtain ⟨D,hD⟩:=ih _ _ (erase_hit_cover (a:=b) hc) hlen
        cases ha : coverSearch k (removeHit a ((a,b)::es)) with
        | some A => exact ⟨a::A,by simp [coverSearch,ha]⟩
        | none => exact ⟨b::D,by simp [coverSearch,ha,hD]⟩

theorem actual_backdoor_search (f : CNF) (k : Nat) (C : List Nat)
    (hC : deletionHorn C f) (hl : C.length≤k) :
    ∃ B, coverSearch k (conflictEdges f)=some B ∧
      deletionHorn B f ∧ B.length≤k := by
  obtain ⟨B,hB⟩:=coverSearch_complete k _ C
    ((cover_iff_deletionHorn C f).mpr hC) hl
  obtain ⟨hc,hh⟩:=coverSearch_sound k _ B hB
  exact ⟨B,hB,(cover_iff_deletionHorn B f).mp hc,hh⟩

-- Physical witness transport: build canonical full-width actual word
-- from a function assignment, then use actual executable RawParser.
def dense (f : CNF) (u : Assignment) : Word :=
  List.ofFn (fun i : Fin (formulaWidth f)=>u i.val)

theorem dense_lit (f : CNF) (u : Assignment) (c : List Literal)
    (l : Literal) (hc:c∈f) (hl:l∈c) :
    litTrue (dense f u) l=true ↔ trueLit u l := by
  have h:=Selector.literal_lt_width hc hl
  unfold dense litTrue trueLit
  rw [List.getElem?_ofFn]
  simp [h]

theorem dense_verify (f : CNF) (u : Assignment) :
    semanticVerify f (dense f u)=true ↔ sat f u := by
  unfold semanticVerify sat
  simp only [dense,List.length_ofFn,beq_self_eq_true,Bool.true_and,
    List.all_eq_true,List.any_eq_true]
  constructor
  · intro h c hc
    obtain ⟨l,hl,ht⟩:=h c hc
    exact ⟨l,hl,(dense_lit f u c l hc hl).mp ht⟩
  · intro h c hc
    obtain ⟨l,hl,ht⟩:=h c hc
    exact ⟨l,hl,(dense_lit f u c l hc hl).mpr ht⟩

theorem dense_raw_verify (f : CNF) (u : Assignment) :
    RawParser.verify (encodeCNF f) (dense f u++[true])=true ↔ sat f u := by
  unfold RawParser.verify
  rw [RawParser.parse_complete, (RawParser.stripMarker_iff _ _).mpr rfl]
  exact dense_verify f u

theorem exact_residual_to_original (f : CNF) (B : List Nat) (σ τ : Assignment) :
    RawParser.verify (encodeCNF f) (dense f (extend B σ τ)++[true])=true ↔
    RawParser.verify (encodeCNF (restriction B σ f))
      (dense (restriction B σ f) τ++[true])=true := by
  rw [dense_raw_verify,dense_raw_verify,restriction_correct]


-- A genuine raw source normal form: arbitrary Horn cores with
-- arbitrary guards whose names come from one compact stock B.
def hornClause (c : List Literal) : Prop :=
  ∀ l ∈ c, ∀ m ∈ c, l.positive=true → m.positive=true →
    l.zeroBasedName=m.zeroBasedName

def guardSource (xs : List (List Literal × List Literal)) : CNF :=
  xs.map fun q=> q.1 ++ q.2

theorem guarded_source_backdoor (B : List Nat)
    (xs : List (List Literal × List Literal))
    (h : ∀ q∈xs, hornClause q.1 ∧ ∀ l∈q.2, l.zeroBasedName∈B) :
    deletionHorn B (guardSource xs) := by
  intro c hc l hl m hm hp hq hnL hnM
  obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hcore,hguard⟩ := h q hmem
  have hl' : l∈q.1 := (List.mem_append.mp hl).elim id
    (fun hh=>False.elim (hnL (hguard l hh)))
  have hm' : m∈q.1 := (List.mem_append.mp hm).elim id
    (fun hh=>False.elim (hnM (hguard m hh)))
  exact hcore l hl' m hm' hp hq

theorem guarded_raw_parser (B : List Nat)
    (xs : List (List Literal × List Literal))
    (h : ∀ q∈xs, hornClause q.1 ∧ ∀ l∈q.2, l.zeroBasedName∈B) :
    ∃ f, RawParser.parse (encodeCNF (guardSource xs))=some f ∧
      deletionHorn B f := by
  exact ⟨_,RawParser.parse_complete _,guarded_source_backdoor B xs h⟩

theorem backdoor_append (B : List Nat) (f g : CNF)
    (hf : deletionHorn B f) (hg : deletionHorn B g) :
    deletionHorn B (f++g) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hf c) (hg c)

theorem exact_append_bits (f g : CNF) :
    encodeCNF (f++g)= (f.map encodeClause).flatten ++ encodeCNF g := by
  simp [encodeCNF,List.map_append,List.flatten_append,List.append_assoc]


-- Standard Horn forward propagation, stated on actual literal clauses.
-- A known true set S is forced in a model u. If all negative names of
-- a Horn clause are in S, its (unique distinct) positive head is forced.
def forcedSet (S : List Nat) (u : Assignment) : Prop :=
  ∀ a∈S, u a=true

def triggered (S : List Nat) (c : List Literal) : Prop :=
  ∀ l∈c, l.positive=false → l.zeroBasedName∈S

theorem horn_head_forced (f : CNF) (c : List Literal) (S : List Nat)
    (a : Literal) (u : Assignment)
    (hc:c∈f) (ha:a∈c) (hp:a.positive=true) (hh:hornClause c)
    (ht:triggered S c) (hs:forcedSet S u) (hSat:sat f u) :
    u a.zeroBasedName=true := by
  obtain ⟨l,hl,htrue⟩:=hSat c hc
  have hpos : l.positive=true := by
    cases he:l.positive
    · have hbad := hs _ (ht l hl he)
      simp [trueLit,he,hbad] at htrue
    · rfl
  have heq := hh a ha l hl hp hpos
  simpa [trueLit,hpos,←heq] using htrue

theorem horn_negative_trigger (f : CNF) (c : List Literal) (S : List Nat)
    (u : Assignment) (hc:c∈f) (hn:∀ l∈c,l.positive=false)
    (ht:triggered S c) (hs:forcedSet S u) : ¬sat f u := by
  intro hSat
  obtain ⟨l,hl,htrue⟩:=hSat c hc
  have hp:=hn l hl
  have hbad:=hs _ (ht l hl hp)
  simp [trueLit,hp,hbad] at htrue

theorem horn_forward_add (f : CNF) (c : List Literal) (S : List Nat)
    (a : Literal) (u : Assignment)
    (hc:c∈f) (ha:a∈c) (hp:a.positive=true) (hh:hornClause c)
    (ht:triggered S c) (hs:forcedSet S u) (hSat:sat f u) :
    forcedSet (a.zeroBasedName::S) u := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hm
  · exact horn_head_forced f c S a u hc ha hp hh ht hs hSat
  · exact hs b hm

def memberAssignment (S : List Nat) : Assignment := fun i=> S.contains i

theorem closed_true_set_sat (f : CNF) (S : List Nat)
    (h : ∀ c∈f, triggered S c →
      ∃ l∈c, l.positive=true ∧ l.zeroBasedName∈S) :
    sat f (memberAssignment S) := by
  intro c hc
  by_cases ht:triggered S c
  · obtain ⟨l,hl,hp,hm⟩:=h c hc ht
    exact ⟨l,hl,by simp [trueLit,memberAssignment,hp,hm]⟩
  · simp only [triggered] at ht
    have hx : ∃ l∈c,l.positive=false ∧ l.zeroBasedName∉S := by
      classical
      apply Classical.byContradiction
      intro hno
      apply ht
      intro l hl hn
      by_cases hm:l.zeroBasedName∈S
      · exact hm
      · exact False.elim (hno ⟨l,hl,hn,hm⟩)
    obtain ⟨l,hl,hp,hm⟩:=hx
    exact ⟨l,hl,by simp [trueLit,memberAssignment,hp,hm]⟩

theorem closed_true_set_actual_val (f : CNF) (S : List Nat)
    (h : ∀ c∈f, triggered S c →
      ∃ l∈c, l.positive=true ∧ l.zeroBasedName∈S) :
    RawParser.verify (encodeCNF f)
      (dense f (memberAssignment S)++[true])=true :=
  (dense_raw_verify f _).mpr (closed_true_set_sat f S h)

#print axioms restriction_correct
#print axioms restriction_horn
#print axioms cover_iff_deletionHorn
#print axioms uncovered_branch
#print axioms coverSearch_sound
#print axioms coverSearch_complete
#print axioms actual_backdoor_search
#print axioms dense_lit
#print axioms dense_raw_verify
#print axioms exact_residual_to_original
#print axioms guarded_source_backdoor
#print axioms guarded_raw_parser
#print axioms backdoor_append
#print axioms exact_append_bits
#print axioms horn_head_forced
#print axioms horn_negative_trigger
#print axioms horn_forward_add
#print axioms closed_true_set_sat
#print axioms closed_true_set_actual_val
end ATG.R3469
