import PaperII
namespace D2866
open ATG.PaperII ATG.PaperII.Selector

def SatC (a : Nat→Bool) (c : List Literal) : Prop :=
  ∃ l ∈ c, a l.zeroBasedName = l.positive

def Set (a : Nat→Bool) (x : Nat) (b : Bool) : Nat→Bool :=
  fun i => if i=x then b else a i

def omits (x : Nat) (c : List Literal) : Prop :=
  ∀ l ∈ c, l.zeroBasedName ≠ x

theorem set_preserves {a : Nat→Bool} {x : Nat} {b : Bool} {c : List Literal}
    (ho : omits x c) : SatC (Set a x b) c ↔ SatC a c := by
  constructor <;> rintro ⟨l,hl,h⟩
  · exact ⟨l,hl,by simpa [Set,ho l hl] using h⟩
  · exact ⟨l,hl,by simpa [Set,ho l hl] using h⟩

def before (x : Nat) (rest pos neg : CNF) : CNF :=
  rest ++ pos.map (fun c => ⟨x,true⟩::c) ++ neg.map (fun c => ⟨x,false⟩::c)

theorem reverse_one (x : Nat) (rest pos neg : CNF) (a : Nat→Bool)
    (hr : ∀ c ∈ rest, SatC a c)
    (hpair : ∀ p ∈ pos, ∀ n ∈ neg, SatC a (p++n))
    (ho : ∀ c ∈ rest++pos++neg, omits x c) :
    ∃ b : Bool, ∀ c ∈ before x rest pos neg, SatC (Set a x b) c := by
  classical
  by_cases hf : ∃ p∈pos, ¬SatC a p
  · refine ⟨true,?_⟩
    intro c hc
    simp only [before,List.mem_append,List.mem_map] at hc
    rcases hc with (hc|⟨p,hp,rfl⟩)|⟨n,hn,rfl⟩
    · exact (set_preserves (ho c (by simp [hc]))).mpr (hr c hc)
    · exact ⟨⟨x,true⟩,by simp,by simp [Set]⟩
    · obtain ⟨p,hp,hbad⟩ := hf
      obtain ⟨l,hl,he⟩ := hpair p hp n hn
      have hln : l ∈ n := by
        rcases List.mem_append.mp hl with hlp|hln
        · exact False.elim (hbad ⟨l,hlp,he⟩)
        · exact hln
      exact ⟨l,by simp [hln],by simpa [Set,ho n (by simp [hn]) l hln] using he⟩
  · refine ⟨false,?_⟩
    intro c hc
    simp only [before,List.mem_append,List.mem_map] at hc
    rcases hc with (hc|⟨p,hp,rfl⟩)|⟨n,hn,rfl⟩
    · exact (set_preserves (ho c (by simp [hc]))).mpr (hr c hc)
    · have hgood : SatC a p := Classical.byContradiction (fun hn=> hf ⟨p,hp,hn⟩)
      obtain ⟨l,hl,he⟩ := hgood
      exact ⟨l,by simp [hl],by simpa [Set,ho p (by simp [hp]) l hl] using he⟩
    · exact ⟨⟨x,false⟩,by simp,by simp [Set]⟩

/-- A retained subsuming clause witnessed true implies the full omitted
resolvent is true. This is the local contract compact DP needs. -/
theorem subsume_true {a : Nat→Bool} {s c : List Literal}
    (hsub : ∀ l ∈ s, l ∈ c) (hs : SatC a s) : SatC a c := by
  obtain ⟨l,hl,he⟩ := hs
  exact ⟨l,hsub l hl,he⟩

def bits (N : Nat) (a : Nat→Bool) : Word := (List.range N).map a

theorem raw_lift (f : CNF) (a : Nat→Bool)
    (h : ∀ c∈f, SatC a c) :
    RawParser.verify (encodeCNF f) (bits (formulaWidth f) a ++ [true]) = true := by
  have hv : semanticVerify f (bits (formulaWidth f) a) = true := by
    apply (semantic_iff _ _).mpr
    refine ⟨by simp [bits],?_⟩
    intro c hc
    obtain ⟨l,hl,he⟩ := h c hc
    refine ⟨l,hl,?_⟩
    have hi := literal_lt_width hc hl
    simp [litTrue,bits,List.getElem?_range hi,he]
  exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,hv⟩

#print axioms set_preserves
#print axioms reverse_one
#print axioms subsume_true
#print axioms raw_lift
end D2866
