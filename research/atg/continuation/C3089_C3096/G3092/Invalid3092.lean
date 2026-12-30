import PaperII
namespace G3092
open ATG.PaperII

/-- Exact actual physical marked input/challenge graphs; wrong-body width
    forces native Val false even if the candidate exposes every code bit. -/
theorem wrong_width_invalid (F : CNF) (w : Word)
    (h : w.length ≠ formulaWidth F) :
    RawParser.verify (encodeCNF F) (w++[true]) = false := by
  cases hv : RawParser.verify (encodeCNF F) (w++[true])
  · rfl
  · exfalso
    have hm : RawParser.stripMarker (w++[true]) = some w :=
      (RawParser.stripMarker_iff _ _).mpr rfl
    simp only [RawParser.verify,RawParser.parse_complete,hm] at hv
    exact h ((Selector.semantic_iff _ _).mp hv).1

/-- One actually false literal clause suffices for the same native
    invalidity irrespective all other candidate coordinates. -/
theorem failed_clause_invalid (F : CNF) (w : Word) (c : List Literal)
    (hc : c∈F) (hf : ∀ l∈c,litTrue w l = false) :
    RawParser.verify (encodeCNF F) (w++[true]) = false := by
  cases hv : RawParser.verify (encodeCNF F) (w++[true])
  · rfl
  · exfalso
    have hm : RawParser.stripMarker (w++[true]) = some w :=
      (RawParser.stripMarker_iff _ _).mpr rfl
    simp only [RawParser.verify,RawParser.parse_complete,hm] at hv
    obtain ⟨l,hl,ht⟩:=((Selector.semantic_iff _ _).mp hv).2 c hc
    rw [hf l hl] at ht
    contradiction

#print axioms wrong_width_invalid
#print axioms failed_clause_invalid
end G3092
