import PaperII
namespace Z2915
open ATG.PaperII ATG.PaperII.Selector

def addBit (f:CNF)(i:Nat)(b:Bool):CNF:=f++[[⟨i,b⟩]]
theorem addBit_width (f:CNF)(i:Nat)(b:Bool)(hi:i<formulaWidth f):
    formulaWidth (addBit f i b)=formulaWidth f := by
  unfold formulaWidth addBit
  unfold formulaWidth clauseWidth at hi
  rw [List.foldl_append]
  simp [clauseWidth]
  omega

theorem addBit_verify (f:CNF)(i:Nat)(b:Bool)(hi:i<formulaWidth f)(a:Word):
    semanticVerify (addBit f i b) a=true ↔
      semanticVerify f a=true ∧ a[i]?=some b := by
  rw [semantic_iff,semantic_iff,addBit_width f i b hi]
  simp only [bodyTrue,addBit,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨⟨ha,fun c hc=>h c (Or.inl hc)⟩,?_⟩
    obtain ⟨l,hl,ht⟩:=h _ (Or.inr rfl)
    simp at hl
    subst l
    unfold litTrue at ht
    cases he:a[i]? with
    | none => simp [he] at ht
    | some v => simp [he] at ht;simp [ht]
  · rintro ⟨⟨ha,h⟩,hb⟩
    refine ⟨ha,?_⟩
    intro c hc
    rcases hc with hc|hc
    · exact h c hc
    · subst c
      exact ⟨⟨i,b⟩,by simp,by simp [litTrue,hb]⟩

def RawSat (w:Word):Prop:=∃a,RawParser.verify w a=true

theorem rawSat_encode (f:CNF):
    RawSat (encodeCNF f) ↔ ∃ a,semanticVerify f a=true := by
  constructor
  · rintro ⟨a,h⟩
    rcases (RawParser.verify_iff _ _).mp h with ⟨bits,hb,g,hg,hs⟩
    have hg':g=f:=RawParser.formula_encoding_injective hg
    exact ⟨bits,hg'▸hs⟩
  · rintro ⟨a,h⟩
    exact ⟨a++[true],(RawParser.verify_iff _ _).mpr ⟨a,rfl,f,rfl,h⟩⟩

theorem child_cover (f:CNF)(i:Nat)(hi:i<formulaWidth f):
    RawSat (encodeCNF f)↔
      RawSat (encodeCNF (addBit f i false))∨
      RawSat (encodeCNF (addBit f i true)) := by
  rw [rawSat_encode,rawSat_encode,rawSat_encode]
  constructor
  · rintro ⟨a,ha⟩
    have hl:=((semantic_iff _ _).mp ha).1
    have hi':i<a.length:=by omega
    have he:a[i]?=some a[i]:=List.getElem?_eq_getElem hi'
    cases hb:a[i] with
    | false => exact Or.inl ⟨a,(addBit_verify f i false hi a).mpr ⟨ha,by simpa [hb] using he⟩⟩
    | true => exact Or.inr ⟨a,(addBit_verify f i true hi a).mpr ⟨ha,by simpa [hb] using he⟩⟩
  · rintro (⟨a,ha⟩|⟨a,ha⟩)
    · exact ⟨a,((addBit_verify f i false hi a).mp ha).1⟩
    · exact ⟨a,((addBit_verify f i true hi a).mp ha).1⟩

def Wrong (D:Word→Bool)(w:Word):Prop:=
  (D w=true∧¬RawSat w)∨(D w=false∧RawSat w)

def triple (f:CNF)(i:Nat):List Word:=
  [encodeCNF f,encodeCNF (addBit f i false),encodeCNF (addBit f i true)]

-- Local GST Lemma3.3 error certificate as actual native CNFs. This
-- proves one member wrong; it does not identify which one by FP.
theorem three_error (D:Word→Bool)(f:CNF)(i:Nat)(hi:i<formulaWidth f)
    (hp:D (encodeCNF f)=true)
    (hf:D (encodeCNF (addBit f i false))=false)
    (ht:D (encodeCNF (addBit f i true))=false):
    ∃ F∈triple f i,Wrong D F := by
  by_cases hs:RawSat (encodeCNF f)
  · rcases (child_cover f i hi).mp hs with h|h
    · exact ⟨_,by simp [triple],Or.inr ⟨hf,h⟩⟩
    · exact ⟨_,by simp [triple],Or.inr ⟨ht,h⟩⟩
  · exact ⟨_,by simp [triple],Or.inl ⟨hp,hs⟩⟩

theorem triple_count (f:CNF)(i:Nat):(triple f i).length=3:=rfl


theorem marked_addBit (f:CNF)(i:Nat)(b:Bool)(hi:i<formulaWidth f)(a:Word):
    RawParser.verify (encodeCNF (addBit f i b)) (a++[true])=true ↔
    RawParser.verify (encodeCNF f) (a++[true])=true ∧ a[i]?=some b := by
  have he:∀ (g:CNF),RawParser.verify (encodeCNF g) (a++[true])=semanticVerify g a:=by
    intro g
    unfold RawParser.verify
    rw [RawParser.parse_complete, (RawParser.stripMarker_iff _ _).mpr rfl]
  rw [he,he,addBit_verify f i b hi a]

def witnessChild (f:CNF)(i:Nat)(a:Word):Word :=
  encodeCNF (addBit f i (a[i]?.getD false))

theorem child_error_with_witness (D:Word→Bool)(f:CNF)(i:Nat)(hi:i<formulaWidth f)
    (a:Word)(ha:RawParser.verify (encodeCNF f) (a++[true])=true)
    (hf:D (encodeCNF (addBit f i false))=false)
    (ht:D (encodeCNF (addBit f i true))=false):
    D (witnessChild f i a)=false ∧
    RawParser.verify (witnessChild f i a) (a++[true])=true := by
  have hsem:semanticVerify f a=true:=by
    unfold RawParser.verify at ha
    rwa [RawParser.parse_complete,(RawParser.stripMarker_iff _ _).mpr rfl] at ha
  have hlen:=((semantic_iff _ _).mp hsem).1
  have hi':i<a.length:=by omega
  have he:a[i]?=some a[i]:=List.getElem?_eq_getElem hi'
  unfold witnessChild
  cases hb:a[i] with
  | false =>
    simp only [he,hb,Option.getD_some]
    exact ⟨hf,(marked_addBit f i false hi a).mpr ⟨ha,by simpa [hb] using he⟩⟩
  | true =>
    simp only [he,hb,Option.getD_some]
    exact ⟨ht,(marked_addBit f i true hi a).mpr ⟨ha,by simpa [hb] using he⟩⟩

#print axioms marked_addBit
#print axioms child_error_with_witness
#print axioms addBit_width
#print axioms addBit_verify
#print axioms rawSat_encode
#print axioms child_cover
#print axioms three_error
#print axioms triple_count
end Z2915
