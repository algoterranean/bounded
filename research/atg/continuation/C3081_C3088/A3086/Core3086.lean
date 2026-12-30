import PaperII
namespace A3086
open ATG.PaperII

def shiftLit (n : Nat) (l : Literal) : Literal := ⟨n+l.zeroBasedName,l.positive⟩
def shiftCNF (n : Nat) (g : CNF) : CNF := g.map (fun c => c.map (shiftLit n))
def endCap (n : Nat) : List Literal := [⟨n-1,true⟩,⟨n-1,false⟩]
def wrapped (f g : CNF) : CNF :=
  f ++ shiftCNF (formulaWidth f) g ++ [endCap (formulaWidth f+formulaWidth g)]

theorem shifted_literal (n : Nat) (a : Word) (l : Literal) :
    litTrue a (shiftLit n l) = litTrue (a.drop n) l := by
  simp [litTrue,shiftLit,List.getElem?_drop]

theorem wrapped_width (f g : CNF) (hp : 0 < formulaWidth f+formulaWidth g) :
    formulaWidth (wrapped f g) = formulaWidth f+formulaWidth g := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    simp only [wrapped,List.mem_append,List.mem_singleton] at hc
    rcases hc with (hf|hg)|hc
    · have := Selector.literal_lt_width hf hl
      omega
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
      have := Selector.literal_lt_width hd hk
      simp [shiftLit]; omega
    · subst c
      simp [endCap] at hl
      rcases hl with rfl|rfl <;> simp <;> omega
  · have hc : endCap (formulaWidth f+formulaWidth g) ∈ wrapped f g := by simp [wrapped]
    have hl : (⟨formulaWidth f+formulaWidth g-1,true⟩ : Literal) ∈
        endCap (formulaWidth f+formulaWidth g) := by simp [endCap]
    have := Selector.literal_lt_width hc hl
    simp at this; omega

theorem wrapped_extract (f g : CNF) (a : Word)
    (hp : 0 < formulaWidth f+formulaWidth g)
    (h : semanticVerify (wrapped f g) a = true) :
    semanticVerify f (a.take (formulaWidth f)) = true ∧
    semanticVerify g (a.drop (formulaWidth f)) = true := by
  obtain ⟨hlen,hb⟩ := (Selector.semantic_iff _ _).mp h
  rw [wrapped_width _ _ hp] at hlen
  constructor
  · apply Selector.restrict_verifies f a (by omega)
    intro c hc
    exact hb c (by simp [wrapped,hc])
  · apply (Selector.semantic_iff _ _).mpr
    refine ⟨by simp [hlen],?_⟩
    intro c hc
    have hmem : c.map (shiftLit (formulaWidth f)) ∈ wrapped f g := by
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    obtain ⟨l,hl,ht⟩:= hb _ hmem
    obtain ⟨k,hk,rfl⟩:= List.mem_map.mp hl
    exact ⟨k,hk,(shifted_literal _ _ _).symm ▸ ht⟩

theorem wrapped_inject (f g : CNF) (a b : Word)
    (hp : 0 < formulaWidth f+formulaWidth g)
    (ha : semanticVerify f a = true) (hb : semanticVerify g b = true) :
    semanticVerify (wrapped f g) (a++b) = true := by
  obtain ⟨hla,hfa⟩ := (Selector.semantic_iff _ _).mp ha
  obtain ⟨hlb,hgb⟩ := (Selector.semantic_iff _ _).mp hb
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨by simp [wrapped_width _ _ hp,hla,hlb],?_⟩
  intro c hc
  simp only [wrapped,List.mem_append,List.mem_singleton] at hc
  rcases hc with (hf|hg)|hc
  · obtain ⟨k,hk,ht⟩ := hfa c hf
    refine ⟨k,hk,?_⟩
    have hk' : k.zeroBasedName < a.length := by rw [hla]; exact Selector.literal_lt_width hf hk
    simp only [litTrue,List.getElem?_append_left hk'] at *
    exact ht
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
    obtain ⟨k,hk,ht⟩:= hgb d hd
    refine ⟨shiftLit (formulaWidth f) k,List.mem_map.mpr ⟨k,hk,rfl⟩,?_⟩
    rw [shifted_literal,← hla]
    simpa using ht
  · subst c
    have hn : formulaWidth f+formulaWidth g-1 < (a++b).length := by
      simp [hla,hlb]; omega
    cases hh : (a++b)[formulaWidth f+formulaWidth g-1] with
    | false =>
      refine ⟨⟨formulaWidth f+formulaWidth g-1,false⟩,by simp [endCap],?_⟩
      simp [litTrue,List.getElem?_eq_getElem hn,hh]
    | true =>
      refine ⟨⟨formulaWidth f+formulaWidth g-1,true⟩,by simp [endCap],?_⟩
      simp [litTrue,List.getElem?_eq_getElem hn,hh]

theorem literal_raw_wrapped_iff (f g : CNF) (hp : 0 < formulaWidth f+formulaWidth g) :
    (∃ w, markedVerifierGraph (encodeCNF (wrapped f g)) w) ↔
      (∃ a, markedVerifierGraph (encodeCNF f) a) ∧
      (∃ b, markedVerifierGraph (encodeCNF g) b) := by
  constructor
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    obtain ⟨hf,hg⟩ := wrapped_extract f g a hp hv
    exact ⟨⟨a.take (formulaWidth f) ++ [true],_,rfl,f,rfl,hf⟩,
      ⟨a.drop (formulaWidth f) ++ [true],_,rfl,g,rfl,hg⟩⟩
  · rintro ⟨⟨w,a,ha,k,hk,hv⟩,⟨u,b,hb,l,hl,hw⟩⟩
    have he := RawParser.formula_encoding_injective hk
    have he' := RawParser.formula_encoding_injective hl
    subst k;subst l
    exact ⟨(a++b)++[true],_,rfl,wrapped f g,rfl,wrapped_inject f g a b hp hv hw⟩

theorem marked_raw_split (f g : CNF) (a : Word)
    (hp : 0 < formulaWidth f+formulaWidth g)
    (h : RawParser.verify (encodeCNF (wrapped f g)) (a++[true]) = true) :
    RawParser.verify (encodeCNF f) (a.take (formulaWidth f)++[true]) = true ∧
    RawParser.verify (encodeCNF g) (a.drop (formulaWidth f)++[true]) = true := by
  have hm : RawParser.stripMarker (a++[true]) = some a :=
    (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hm] at h
  obtain ⟨hf,hg⟩ := wrapped_extract _ _ _ hp h
  constructor
  · exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,hf⟩
  · exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,hg⟩

theorem prefix_unit_binding (f g : CNF) (a : Word) (i : Nat) (b : Bool)
    (hp : 0 < formulaWidth f+formulaWidth g)
    (hu : [⟨i,b⟩] ∈ f)
    (h : RawParser.verify (encodeCNF (wrapped f g)) (a++[true]) = true) :
    a[i]? = some b := by
  have hm : RawParser.stripMarker (a++[true]) = some a :=
    (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hm] at h
  have hb := (Selector.semantic_iff _ _).mp h
  obtain ⟨l,hl,ht⟩ := hb.2 [⟨i,b⟩] (by simp [wrapped,hu])
  simp only [List.mem_singleton] at hl
  subst l
  unfold litTrue at ht
  split at ht
  · contradiction
  · rename_i v hv
    have he : v = b := by simpa using ht
    simpa [he] using hv

/-- Exact historical count transfer for arbitrary independently variable cores.
    The accepted-prefix width compatibility is supplied by literal descriptor
    unit binding, not by an assumption that the core or history matches. -/
theorem graft_count_transfer
    (F G : Nat → CNF) (a b : Nat → Nat → Word) (S : Nat → Prop)
    (modulus : Nat → Option Nat)
    (hp : ∀ m, 0 < formulaWidth (F m)+formulaWidth (G m))
    (widthGuard : ∀ j m, S m →
      RawParser.verify (encodeCNF (wrapped (F m) (G m))) ((a j m++b j m)++[true]) = true →
      (a j m).length = formulaWidth (F m))
    (hm : CountModulus RawParser.verify (fun j m => a j m++[true])
      (fun m => encodeCNF (F m)) S modulus) :
    CountModulus RawParser.verify (fun j m => (a j m++b j m)++[true])
      (fun m => encodeCNF (wrapped (F m) (G m))) S modulus := by
  have project : ∀ j m, S m →
      RawParser.verify (encodeCNF (wrapped (F m) (G m))) ((a j m++b j m)++[true]) = true →
      RawParser.verify (encodeCNF (F m)) (a j m++[true]) = true := by
    intro j m hs hv
    have h := (marked_raw_split _ _ _ (hp m) hv).1
    rw [← widthGuard j m hs hv] at h
    simpa using h
  intro j hj
  obtain ⟨m,hS,hv⟩ := hj
  obtain ⟨B,hB,E,hE,hLen,hMem⟩ := hm j ⟨m,hS,project j m hS hv⟩
  exact ⟨B,hB,E,hE,hLen,fun n hs h => hMem n hs (project j n hs h)⟩

#print axioms shifted_literal
#print axioms wrapped_width
#print axioms wrapped_extract
#print axioms wrapped_inject
#print axioms literal_raw_wrapped_iff
#print axioms marked_raw_split
#print axioms prefix_unit_binding
#print axioms graft_count_transfer
end A3086
