import Core3086
namespace G3100
open ATG.PaperII

/-- Old literal suffix-graft alias. A known true suffix assignment may
    be attached to any actual core witness, and projecting the resulting
    full body's core prefix recovers the SAME chosen core witness. -/
theorem actual_alias_lift_retract (F T : CNF) (a b : Word)
    (hp : 0 < formulaWidth F+formulaWidth T)
    (ha : RawParser.verify (encodeCNF F) (a++[true])=true)
    (hb : RawParser.verify (encodeCNF T) (b++[true])=true) :
    RawParser.verify (encodeCNF (A3086.wrapped F T))
      ((a++b)++[true])=true ∧ (a++b).take (formulaWidth F)=a := by
  have hma : RawParser.stripMarker (a++[true])=some a :=
    (RawParser.stripMarker_iff _ _).mpr rfl
  have hmb : RawParser.stripMarker (b++[true])=some b :=
    (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hma] at ha
  simp only [RawParser.verify,RawParser.parse_complete,hmb] at hb
  constructor
  · exact (RawParser.verify_iff _ _).mpr ⟨_,rfl,_,rfl,A3086.wrapped_inject F T a b hp ha hb⟩
  · have hw:=((Selector.semantic_iff _ _).mp ha).1
    rw [←hw]
    simp

/-- Actual invalid core witness cannot become accepted by attaching
    an arbitrary suffix, when the prefix width is exact. -/
theorem actual_alias_invalid_core (F T : CNF) (a b : Word)
    (hp : 0 < formulaWidth F+formulaWidth T)
    (hw : a.length=formulaWidth F)
    (bad : RawParser.verify (encodeCNF F) (a++[true])=false) :
    RawParser.verify (encodeCNF (A3086.wrapped F T)) ((a++b)++[true])=false := by
  cases h : RawParser.verify (encodeCNF (A3086.wrapped F T)) ((a++b)++[true])
  · rfl
  · exfalso
    have hcore := (A3086.marked_raw_split F T (a++b) hp h).1
    rw [←hw,List.take_left] at hcore
    rw [bad] at hcore
    contradiction

#print axioms actual_alias_lift_retract
#print axioms actual_alias_invalid_core
end G3100
