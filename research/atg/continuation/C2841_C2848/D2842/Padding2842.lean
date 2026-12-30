import PaperII
namespace D2842
open ATG.PaperII ATG.PaperII.Selector

theorem width_append_mono (f g : CNF) :
    formulaWidth f ≤ formulaWidth (f++g) := by
  apply width_le
  intro c hc l hl
  exact literal_lt_width (show c ∈ f++g from List.mem_append.mpr (Or.inl hc)) hl

theorem padding_project (f g : CNF) (a : Word)
    (h : RawParser.verify (encodeCNF (f++g)) (a++[true]) = true) :
    RawParser.verify (encodeCNF f) ((a.take (formulaWidth f))++[true]) = true := by
  have hs : semanticVerify (f++g) a = true := by
    simpa [RawParser.verify,RawParser.parse_complete,RawParser.stripMarker] using h
  obtain ⟨hlen,hbody⟩ := (semantic_iff _ _).mp hs
  have hf : bodyTrue f a := fun c hc => hbody c (List.mem_append.mpr (Or.inl hc))
  have ht := restrict_verifies f a (by rw [hlen]; exact width_append_mono f g) hf
  exact (RawParser.verify_iff _ _).mpr ⟨a.take (formulaWidth f),rfl,f,rfl,ht⟩

theorem fresh_positive_true (a : Word) (n i : Nat)
    (h : a.length ≤ i) (h' : i < a.length+n) :
    litTrue (a++List.replicate n true) ⟨i,true⟩ = true := by
  simp [litTrue,List.getElem?_append_right h,show i-a.length<n by omega]

/-- Every added clause has a positive fresh variable, so all-true
padding lifts each original solution without imposing constraints on it. -/
theorem padding_extend (f g : CNF) (a : Word) (n : Nat)
    (ha : semanticVerify f a = true)
    (hwidth : formulaWidth (f++g) ≤ a.length+n)
    (hg : ∀ c ∈ g, ∃ l ∈ c, l.positive=true ∧
      a.length ≤ l.zeroBasedName ∧ l.zeroBasedName < a.length+n) :
    RawParser.verify (encodeCNF (f++g))
      ((a++List.replicate n true).take (formulaWidth (f++g)) ++ [true]) = true := by
  obtain ⟨hlen,hbody⟩ := (semantic_iff _ _).mp ha
  have hh : bodyTrue (f++g) (a++List.replicate n true) := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨l,hl,ht⟩ := hbody c hc
      have hi : l.zeroBasedName < a.length := by rw [hlen]; exact literal_lt_width hc hl
      exact ⟨l,hl,by simpa [litTrue,List.getElem?_append_left hi] using ht⟩
    · obtain ⟨l,hl,hp,hi,hj⟩ := hg c hc
      rcases l with ⟨i,p⟩
      change p=true at hp
      change a.length≤i at hi
      change i<a.length+n at hj
      subst p
      exact ⟨⟨i,true⟩,hl,fresh_positive_true a n i hi hj⟩
  have ht := restrict_verifies (f++g) (a++List.replicate n true)
    (by simpa using hwidth) hh
  exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,ht⟩

/-- Prefix weakening preserves a winning disjunction: arbitrary dummy
challenges can be introduced independently of the original proof. -/
theorem dummy_prefix {old : Prop} (h : old) (dummy : Prop) : dummy ∨ old :=
  Or.inr h

#print axioms width_append_mono
#print axioms padding_project
#print axioms fresh_positive_true
#print axioms padding_extend
#print axioms dummy_prefix
end D2842
