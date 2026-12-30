import FunctionalAlias3103
namespace G3108
open Root3103 ATG.PaperII

/-- The actual contiguous fresh gate must equal its evaluation, not just
    admit some extension. This is the active input-row clause. -/
theorem forced_gate (F F' : CNF) (i j : Nat)
    (hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)
    (hm:∀ c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f)
    (a:Word) (b:Bool) (hw:a.length=formulaWidth F)
    (h:semanticVerify F' (a++[b])=true) :
    b=f (a[i]'(by omega)) (a[j]'(by omega)) := by
  have hia : i<a.length := by omega
  have hja : j<a.length := by omega
  let x:=a[i]'hia
  let y:=a[j]'hja
  have hc : gcl i j (formulaWidth F) f x y ∈ F' := by
    apply (hm _).mpr
    right
    cases x <;> cases y <;> simp [gates]
  obtain ⟨l,hl,ht⟩ := ((Selector.semantic_iff _ _).mp h).2 _ hc
  simp only [gcl,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · simp [litTrue,List.getElem?_append_left hia,List.getElem?_eq_getElem hia,x] at ht
  · simp [litTrue,List.getElem?_append_left hja,List.getElem?_eq_getElem hja,y] at ht
  · simpa [litTrue,←hw,x,y] using ht

/-- All candidate checks, not merely positive witness existence. A
    coherent explicit lift has exactly the same validation as its core. -/
theorem extension_check_iff (F F' : CNF) (i j : Nat)
    (hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)
    (hm:∀ c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f)
    (a:Word) (b:Bool) (hw:a.length=formulaWidth F) :
    semanticVerify F' (a++[b])=true ↔
    semanticVerify F a=true ∧ b=f (a[i]'(by omega)) (a[j]'(by omega)) := by
  constructor
  · intro he
    have hc:=extension_project F F' i j hi hj f hm (a++[b]) he
    exact ⟨by simpa [←hw] using hc,forced_gate F F' i j hi hj f hm a b hw he⟩
  · rintro ⟨ha,hb⟩
    subst b
    have hia:i<a.length:=by omega
    have hja:j<a.length:=by omega
    obtain ⟨_,hbody⟩ := (Selector.semantic_iff _ _).mp ha
    apply (Selector.semantic_iff _ _).mpr
    refine ⟨by simp [extension_width F F' i j hi hj f hm,hw],?_⟩
    intro c hc
    rcases (hm c).mp hc with hc|hc
    · obtain ⟨l,hl,ht⟩:=hbody c hc
      have hidx:l.zeroBasedName<a.length:=by rw [hw];exact Selector.literal_lt_width hc hl
      exact ⟨l,hl,by simpa [litTrue,List.getElem?_append_left hidx] using ht⟩
    · rw [←hw] at hc
      simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> exact gate_clause a i j hia hja f _ _

theorem marked_coherent_iff (F F' : CNF) (i j : Nat)
    (hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)
    (hm:∀ c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f)
    (a:Word)(hw:a.length=formulaWidth F) :
    RawParser.verify (encodeCNF F') ((a++[f (a[i]'(by omega)) (a[j]'(by omega))])++[true])=true
      ↔ RawParser.verify (encodeCNF F) (a++[true])=true := by
  let b:=f (a[i]'(by omega)) (a[j]'(by omega))
  change RawParser.verify (encodeCNF F') ((a++[b])++[true])=true ↔ _
  have hm1:RawParser.stripMarker ((a++[b])++[true])=some (a++[b]):=
    (RawParser.stripMarker_iff _ _).mpr rfl
  have hm2:RawParser.stripMarker (a++[true])=some a:=
    (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hm1,hm2]
  rw [extension_check_iff F F' i j hi hj f hm a b hw]
  simp [b]

/-- Arbitrary finite sequence of fresh contiguous functional extensions,
    clause interleavings allowed at each step. Coherence applies whether
    the original candidate was valid or invalid. -/
inductive LiftChain : CNF→Word→CNF→Word→Prop where
  | base (F:CNF)(a:Word) : LiftChain F a F a
  | step {F G H:CNF}{a b:Word}
      (h:LiftChain F a G b)
      (i j:Nat)(hi:i<formulaWidth G)(hj:j<formulaWidth G)
      (f:Bool→Bool→Bool)(hw:b.length=formulaWidth G)
      (hm:∀ c:List Literal,c∈H↔c∈G∨c∈gates i j (formulaWidth G) f) :
      LiftChain F a H (b++[f (b[i]'(by omega)) (b[j]'(by omega))])

theorem chain_marked_iff {F H:CNF}{a c:Word}(h:LiftChain F a H c) :
    RawParser.verify (encodeCNF H) (c++[true])=true ↔
      RawParser.verify (encodeCNF F) (a++[true])=true := by
  induction h with
  | base => rfl
  | step h i j hi hj f hw hm ih =>
    exact (marked_coherent_iff _ _ i j hi hj f hm _ hw).trans ih

theorem chain_prefix {F H:CNF}{a c:Word}(h:LiftChain F a H c) :
    a <+: c := by
  induction h with
  | base => exact ⟨[],by simp⟩
  | step h i j hi hj f hw hm ih =>
    exact ih.trans (List.prefix_append _ _)

#print axioms chain_marked_iff
#print axioms chain_prefix
#print axioms forced_gate
#print axioms extension_check_iff
#print axioms marked_coherent_iff
end G3108
