import PaperII
namespace ATG.PA2564.Raw
open ATG.PaperII
open ATG.PaperII.Selector

def positiveUnits (v : Nat) : CNF :=
  (List.range v).map (fun i => [⟨i,true⟩])

theorem units_width (v : Nat) : formulaWidth (positiveUnits v)=v := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hc
    subst c
    simp at hl
    rw [hl]
    exact List.mem_range.mp hi
  · cases v with
    | zero => exact Nat.zero_le _
    | succ v =>
      have hc : [⟨v,true⟩] ∈ positiveUnits (v+1) :=
        List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),rfl⟩
      have hi := literal_lt_width hc (show (⟨v,true⟩ : Literal) ∈ [⟨v,true⟩] by simp)
      change v<formulaWidth (positiveUnits (v+1)) at hi
      omega

theorem units_unique (v : Nat) (w : Word) :
    semanticVerify (positiveUnits v) w=true ↔ w=List.replicate v true := by
  rw [semantic_iff,units_width]
  constructor
  · rintro ⟨hlen,hbody⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi hj
    have hc : [⟨i,true⟩] ∈ positiveUnits v :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨l,hl,hv⟩ := hbody _ hc
    simp at hl
    subst l
    rw [List.getElem_replicate]
    simp [litTrue,List.getElem?_eq_getElem hi] at hv
    exact hv
  · intro hw
    subst w
    constructor
    · simp
    · intro c hc
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hc
      subst c
      refine ⟨⟨i,true⟩,by simp,?_⟩
      simp [litTrue,List.mem_range.mp hi]

theorem marked_unique (v : Nat) (w : Word) :
    RawParser.verify (encodeCNF (positiveUnits v)) w=true ↔
      w=List.replicate v true++[true] := by
  rw [RawParser.verify_iff]
  constructor
  · rintro ⟨bits,hbits,f,hf,hv⟩
    have he := RawParser.formula_encoding_injective hf
    subst f
    rw [(units_unique v bits).mp hv] at hbits
    exact hbits.symm
  · intro hw
    exact ⟨List.replicate v true,hw.symm,positiveUnits v,rfl,
      (units_unique _ _).mpr rfl⟩

/-- All possible marked dense guesses are syntactically acceptable
outputs of an unfiltered nondeterministic guesser. Only one is valid
on the genuine raw unit family. -/
def guesses (v : Nat) (w : Word) : Prop :=
  ∃ bits : Word, bits.length=v ∧ w=bits++[true]

theorem all_true_guess (v : Nat) :
    guesses v (List.replicate v true++[true]) :=
  ⟨List.replicate v true,by simp,rfl⟩

theorem unique_valid_guess (v : Nat) (w : Word)
    (hw : RawParser.verify (encodeCNF (positiveUnits v)) w=true) :
    w=List.replicate v true++[true] :=
  (marked_unique v w).mp hw

#print axioms units_width
#print axioms units_unique
#print axioms marked_unique
#print axioms unique_valid_guess
end ATG.PA2564.Raw
