import LastYes3190
namespace A3230
open ATG.PaperII (Word)
open ATG.PaperII
open PaperI.Native
open ATG.PaperII.SaturatedSourceHull
open A2966 A2990 A2998 A3190
open ATG.PaperII.Loader ATG.PaperII.CanonicalRecords

/-- Full suffix coverage for ANY actual selectors, after a genuine
passing prechecks and timely first-terminal YES frame, is equivalent
to unsatisfiability of this literal query. -/
theorem full_coverage_iff (A : Code) (F challenge : Word) (r : NativeReply)
    (ha : parseMarked .decision (markedCode .decision A)=some A)
    (hs : r.yes=true)
    (hv : NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes)
    (prechecks suffix : Word → Bool)
    (pre : ∀ a, prechecks a=true)
    (win : ∀ a, !prechecks a || !(nativeQ (markedCode .decision A) (mark F)
      (degreeWord r.degree) challenge (replyWord {r with assignment:=a})) || !suffix a = true) :
    (∀ a, RawParser.verify (mark F) a=true → suffix a=true) ↔
    (∀ a, RawParser.verify (mark F) a=false) := by
  constructor
  · intro covers a
    cases h : RawParser.verify (mark F) a
    · rfl
    · have p := pre a
      have s := covers a h
      have t := win a
      rw [p,s,actual_yes_fiber A F challenge a r ha hs hv,h] at t
      simp at t
  · intro neg a h
    rw [neg a] at h
    contradiction

/-- Even one additional actual timely YES record can encode an
arbitrary Boolean circuit's tautology in a guarded continuation. -/
theorem circuit_coverage_iff {α : Type} (A : Code) (G w good bad : Word)
    (r : NativeReply)
    (ha : parseMarked .decision (markedCode .decision A)=some A)
    (hs : r.yes=true)
    (hv : NativeVerdict A r.degree G r.elapsed r.trace r.clock r.yes)
    (hg : RawParser.verify (mark G) good=true)
    (hb : RawParser.verify (mark G) bad=false)
    (C : α → Bool) :
    (∀ x, nativeQ (markedCode .decision A) (mark G) (degreeWord r.degree) w
      (replyWord {r with assignment := if C x then good else bad})=true) ↔
    (∀ x, C x=true) := by
  have h (x : α) : nativeQ (markedCode .decision A) (mark G) (degreeWord r.degree) w
      (replyWord {r with assignment := if C x then good else bad})=C x := by
    rw [actual_yes_fiber A G w _ r ha hs hv]
    cases hC : C x <;> simp [hC,hg,hb]
  simp [h]

#print axioms full_coverage_iff
#print axioms circuit_coverage_iff
end A3230
