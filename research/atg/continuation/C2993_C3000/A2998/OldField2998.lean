import NativeOuter2998
import PaperIIFormedTerminalNames
import PaperIIControllerPreCompose1068
namespace A2998
open A2990 A2966
open PaperI.Native PaperI.NativeFormula PaperI.ClockedTerminal
open ATG.PaperII (Word)
open ATG.PaperII.Loader ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.FormedTerminalNames

/-- Exact source old bounded record formula with literal supplied fields.
Not the standard existential P=NP equivalence. -/
theorem oldField_raw_complete (A:Code)(F challenge:Word)(r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (h:ClockedRecord listModel (markedCode .decision A) (mark F)
        A.q (width A.q) F.length r.elapsed r.degree r.trace r.clock r.yes)
    (hv:(if r.yes then ATG.PaperII.RawParser.verify (mark F) r.assignment
      else !ATG.PaperII.RawParser.verify (mark F) challenge)=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord r.degree) challenge (replyWord r)=true:=by
  obtain ⟨C,raw,hC,hq,hb,hF,hn,hV⟩:=(clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mp h
  rw [ha] at hC
  cases hC
  have he:F=raw:=by
    have he' :=congrArg unmark hF
    simpa [unmark_mark] using he'
  subst raw
  exact nativeQ_complete A F challenge r ha hV hv

theorem oldField_raw_sound (E F u challenge z:Word)(h:nativeQ E F u challenge z=true):
    ∃ r A raw,parseReply z=some r∧u=degreeWord r.degree∧
      parseMarked .decision E=some A∧F=mark raw∧
      ClockedRecord listModel E F A.q (width A.q) raw.length r.elapsed r.degree r.trace r.clock r.yes∧
      (if r.yes then ATG.PaperII.RawParser.verify F r.assignment
       else !ATG.PaperII.RawParser.verify F challenge)=true:=by
  obtain ⟨r,A,raw,hr,hu,ha,hF,hV,hv⟩:=nativeQ_sound E F u challenge z h
  have he:=unmark_exact hF
  exact ⟨r,A,raw,hr,hu,ha,he,(clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mpr
    ⟨A,raw,ha,rfl,rfl,he,rfl,hV⟩,hv⟩

theorem oldField_arbitrary_complete (E F challenge:Word)(q b n:Nat)(r:NativeReply)
    (h:ClockedRecord listModel E F q b n r.elapsed r.degree r.trace r.clock r.yes)
    (hv:(if r.yes then ATG.PaperII.RawParser.verify F r.assignment
      else !ATG.PaperII.RawParser.verify F challenge)=true):
    nativeQ E F (degreeWord r.degree) challenge (replyWord r)=true:=by
  obtain ⟨A,raw,ha,hq,hb,hF,hn,hV⟩:=(clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mp h
  have he:=ATG.PaperII.ControllerPreCompose1068.parsed_exact .decision E A ha
  rw [he,hF]
  exact nativeQ_complete A raw challenge r (by simpa [he] using ha) hV (by simpa [hF] using hv)

#print axioms oldField_raw_complete
#print axioms oldField_raw_sound
#print axioms oldField_arbitrary_complete
end A2998
