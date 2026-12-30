import Core3086
namespace A3142
open ATG.PaperII

def parity : Word→Bool
  | []=>false
  | b::bs=>xor b (parity bs)

def pad (b : Bool) (s : Nat) : Word := b::List.replicate (s-1) false

theorem parity_false_pad (s : Nat) : parity (List.replicate s false)=false := by
  induction s with
  | zero=>rfl
  | succ s ih=>simp [List.replicate_succ,parity,ih]

theorem pad_length (b : Bool) (s : Nat) (hs : 0<s) : (pad b s).length=s := by
  simp [pad];omega

theorem pad_parity (b : Bool) (s : Nat) : parity (pad b s)=b := by
  simp [pad,parity,parity_false_pad]

def tautPad (s : Nat) : CNF := [[⟨s-1,true⟩,⟨s-1,false⟩]]

theorem tautPad_width (s : Nat) (hs : 0<s) : formulaWidth (tautPad s)=s := by
  simp [formulaWidth,clauseWidth,tautPad]
  omega

theorem tautPad_valid (s : Nat) (hs : 0<s) (b : Word) (hb : b.length=s) :
    semanticVerify (tautPad s) b=true := by
  have hi : s-1<b.length := by omega
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨by rw [tautPad_width _ hs];exact hb,?_⟩
  intro c hc
  simp [tautPad] at hc
  subst c
  cases he:b[s-1] with
  | false => exact ⟨⟨s-1,false⟩,by simp,by simp [litTrue,List.getElem?_eq_getElem hi,he]⟩
  | true => exact ⟨⟨s-1,true⟩,by simp,by simp [litTrue,List.getElem?_eq_getElem hi,he]⟩

def selectedSummary (n : Nat) (a : Word) : Word×Bool :=
  (a.take n,parity (a.drop n))
def representativeWord (n s : Nat) (a : Word) : Word :=
  a.take n ++ pad (parity (a.drop n)) s

/-- The same literal marked raw input has a canonical selected witness
    with the retained core prefix and same hidden-tail parity. This is
    a witness-field right inverse, not equality of physical receipts. -/
theorem actual_selected_retract (F : CNF) (s : Nat) (hs : 0<s) (a : Word)
    (hv : RawParser.verify (encodeCNF (A3086.wrapped F (tautPad s))) (a++[true])=true) :
    RawParser.verify (encodeCNF (A3086.wrapped F (tautPad s)))
       (representativeWord (formulaWidth F) s a++[true])=true ∧
    selectedSummary (formulaWidth F) (representativeWord (formulaWidth F) s a)
      =selectedSummary (formulaWidth F) a := by
  have hp : 0<formulaWidth F+formulaWidth (tautPad s) := by rw [tautPad_width _ hs];omega
  have hf := (A3086.marked_raw_split F (tautPad s) a hp hv).1
  have hm : RawParser.stripMarker (a.take (formulaWidth F)++[true])=
      some (a.take (formulaWidth F)) := (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hm] at hf
  have hlen := (Selector.semantic_iff _ _).mp hf |>.1
  have hpad := tautPad_valid s hs (pad (parity (a.drop (formulaWidth F))) s)
    (pad_length _ _ hs)
  constructor
  · exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,A3086.wrapped_inject _ _ _ _ hp hf hpad⟩
  · unfold selectedSummary representativeWord
    rw [←hlen]
    simp [hlen,pad_parity]

/-- Exact arbitrary-core true/false acceptance for every proper-width
    free padding tail. This supports every-fiber selected-witness lift
    even if different actual histories select different padding widths. -/
theorem actual_free_padding_iff (F : CNF) (s : Nat) (hs : 0<s) (a b : Word)
    (ha : a.length=formulaWidth F) (hb : b.length=s) :
    RawParser.verify (encodeCNF (A3086.wrapped F (tautPad s)))
       ((a++b)++[true])=true ↔
    RawParser.verify (encodeCNF F) (a++[true])=true := by
  have hp : 0<formulaWidth F+formulaWidth (tautPad s) := by rw [tautPad_width _ hs];omega
  constructor
  · intro h
    have hcore := (A3086.marked_raw_split F (tautPad s) (a++b) hp h).1
    rw [←ha,List.take_left] at hcore
    exact hcore
  · intro h
    have hm : RawParser.stripMarker (a++[true])=some a :=
      (RawParser.stripMarker_iff _ _).mpr rfl
    simp only [RawParser.verify,RawParser.parse_complete,hm] at h
    exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,
      A3086.wrapped_inject _ _ _ _ hp h (tautPad_valid s hs b hb)⟩

#print axioms parity_false_pad
#print axioms pad_length
#print axioms pad_parity
#print axioms tautPad_width
#print axioms tautPad_valid
#print axioms actual_selected_retract
#print axioms actual_free_padding_iff
end A3142
