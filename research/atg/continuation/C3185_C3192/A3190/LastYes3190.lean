import NativeOuter2998
namespace A3190
open ATG.PaperII (Word)
open ATG.PaperII
open PaperI.Native
open ATG.PaperII.SaturatedSourceHull
open A2966 A2990 A2998
open ATG.PaperII.Loader ATG.PaperII.CanonicalRecords

/-- Original six-field reply: fix actual timely YES trace/clock, vary
only actual marked assignment. Checker is precisely historical Val. -/
theorem actual_yes_fiber (A:Code) (F challenge a:Word) (r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (hs:r.yes=true)
    (hv:NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes) :
    nativeQ (markedCode .decision A) (mark F) (degreeWord r.degree) challenge
      (replyWord {r with assignment:=a})=RawParser.verify (mark F) a := by
  let v : NativeReply := {r with assignment:=a}
  change nativeQ (markedCode .decision A) (mark F) (degreeWord v.degree) challenge
      (replyWord v)=RawParser.verify (mark F) v.assignment
  cases he:RawParser.verify (mark F) v.assignment with
  | true =>
    apply nativeQ_complete A F challenge v ha hv
    simpa [v,hs] using he
  | false =>
    cases hq:nativeQ (markedCode .decision A) (mark F) (degreeWord v.degree) challenge (replyWord v)
    · rfl
    · rw [nativeQ_roundtrip] at hq
      obtain ⟨B,raw,_,_,_,hval⟩:=signedNative_sound _ _ _ _ hq
      have ht : RawParser.verify (mark F) v.assignment=true:=by
        simpa [v,hs] using hval
      rw [he] at ht
      contradiction

/-- Fixed all-passing actual prior outcomes, universal last failure:
every assignment fails literal historical Val, without searching for it. -/
theorem last_yes_universal (A:Code) (F challenge:Word) (r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (hs:r.yes=true)
    (hv:NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes)
    (pre:List Bool) (hp:pre.all id=true)
    (win:∀ a,(pre.any (! ·) || !(nativeQ (markedCode .decision A) (mark F)
      (degreeWord r.degree) challenge (replyWord {r with assignment:=a})))=true) :
    ∀ a,RawParser.verify (mark F) a=false := by
  intro a
  have hnone : pre.any (! ·)=false := by
    cases h:pre.any (! ·)
    · rfl
    · obtain ⟨b,hb,hn⟩:=List.any_eq_true.mp h
      have ht := (List.all_eq_true.mp hp) b hb
      cases b <;> simp_all
  have hw:=win a
  rw [hnone,actual_yes_fiber A F challenge a r ha hs hv] at hw
  simpa using hw

#print axioms actual_yes_fiber
#print axioms last_yes_universal
end A3190
