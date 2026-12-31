import FixedReply3363
namespace ATG.PaperII.FixedReply3363
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PaperI.Native

theorem fixedPositive_sound (A:Code)(F w:Word)(d:Nat)
    (hw:RawParser.verify (mark F) w=true)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
      (replyWord (fixedReply A F d w))=true):
    0<fixedTime A F d ∧ (fixedReply A F d w).yes=true:=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [reply_roundtrip] at hr
  have hh:r=fixedReply A F d w:=(Option.some.inj hr).symm
  subst r
  obtain ⟨W,hW⟩:=hV.1
  have hy:(fixedReply A F d w).yes=true:=by
    cases hsign:(fixedReply A F d w).yes <;> simp [hsign,hw] at hpol ⊢
  exact ⟨hW.2.1.2.1,hy⟩

theorem fixedPositive_iff (A:Code)(F w:Word)(d:Nat)
    (hA:Legal .decision A)(hd:0<d)(hw:RawParser.verify (mark F) w=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
      (replyWord (fixedReply A F d w))=true ↔
    0<fixedTime A F d ∧ (fixedReply A F d w).yes=true := by
  constructor
  · exact fixedPositive_sound A F w d hw
  · rintro ⟨ht,hy⟩
    exact fixedPositive_complete A F w d hA hd hw ht hy

theorem hardCheck_timely (A:Code)(cut F w:Word)(d:Nat)(hA:Legal .decision A)(hd:0<d):
    HardCheck A cut F w d=true ↔
    RawParser.verify (mark F) w=true ∧ cut.length≤F.length ∧
      ¬ (0<fixedTime A F d ∧ (fixedReply A F d w).yes=true):=by
  unfold HardCheck
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hw,hcut⟩,hno⟩
    refine ⟨hw,hcut,fun h=>?_⟩
    have hy:=(fixedPositive_iff A F w d hA hd hw).mpr h
    rw [hno] at hy
    contradiction
  · rintro ⟨hw,hcut,hno⟩
    refine ⟨⟨hw,hcut⟩,?_⟩
    cases he:nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
      (replyWord (fixedReply A F d w)) with
    | false=>rfl
    | true=>exact False.elim (hno ((fixedPositive_iff A F w d hA hd hw).mp he))

#print axioms fixedPositive_sound
#print axioms fixedPositive_iff
#print axioms hardCheck_timely
end ATG.PaperII.FixedReply3363
