import PaperIIPCMVerifyLink
namespace ATG.PaperII.PCMVerifyPreparedReduction
open PaperI.Native PCMKernelClosure PCMClocked PCMClockedChecker

/-- Marker validity is itself a represented native Boolean predicate,
using the already proved generic native word/Boolean composition. -/
def validMark (w : Word) : Bool := mark (strip w)==w

theorem validMark_rep : BRep validMark := by
  have hf:WRep (fun w=>mark (strip w)):=PCMWordCompFull.wordComp _ _ PCMMarker.marker_rep PCMStrip.strip_rep
  have hg:=PCMPairFull.pair _ _ hf PCMIdentity.identity_rep
  have hb:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hg
  simpa [validMark,eqPair,left_pair,right_pair] using hb

theorem validMark_iff (w : Word) : validMark w=true ↔ ∃ b : Word,w=mark b := by
  constructor
  · intro h
    exact ⟨strip w,(beq_iff_eq.mp h).symm⟩
  · rintro ⟨b,rfl⟩
    simp [validMark,strip,unmark_mark]

theorem verify_true_marked {F a : Word} (h:RawParser.verify F a=true) :
    validMark F=true ∧ validMark a=true := by
  obtain ⟨b,hb,f,hf,hv⟩:=(RawParser.verify_iff _ _).mp h
  refine ⟨(validMark_iff _).mpr ⟨(f.map encodeClause).flatten,?_⟩,(validMark_iff _).mpr ⟨b,hb.symm⟩⟩
  exact hf.symm

def prepared (w : Word) : Word := pairRaw (strip (right w)) (strip (left w))

theorem prepared_rep : WRep prepared := by
  have hA:=PCMWordCompFull.wordComp strip right PCMStrip.strip_rep PCMRight.right_rep
  have hF:=PCMWordCompFull.wordComp strip left PCMStrip.strip_rep PCMLeft.left_rep
  exact PCMPairFull.pair _ _ hA hF

/-- The remaining exact ordinary decision routine need only be correct on the
genuinely rearranged wire (unmarked assignment then formula body). The
outer, already verified native compilers check both original markers,
reject malformed original pairs, and arrange the body to end at the
actual physical right sentinel. No correctness assumption on malformed
prepared wires is needed; the native composed transducer never supplies
one. -/
theorem verify_of_prepared (r : PCMEnum.Routine)
    (hr:∀ a F,decisionRaw r (PCMVerifyLoadCode.wire a F)=RawParser.verify (mark F) (mark a)) :
    BRep verifyPair := by
  have hl:=PCMBooleanComp.boolComp validMark left validMark_rep PCMLeft.left_rep
  have hR:=PCMBooleanComp.boolComp validMark right validMark_rep PCMRight.right_rep
  have hV:=PCMBooleanComp.boolComp (decisionRaw r) prepared (decisionRaw_rep r) prepared_rep
  have h:=PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ hl hR) hV
  have he:(fun w=>(validMark (left w)&&validMark (right w))&&decisionRaw r (prepared w))=verifyPair:=by
    funext w
    by_cases hL:validMark (left w)=true
    · by_cases hR':validMark (right w)=true
      · obtain ⟨F,hF⟩:=(validMark_iff _).mp hL
        obtain ⟨a,ha⟩:=(validMark_iff _).mp hR'
        simp only [hL,hR',Bool.true_and,verifyPair,prepared]
        rw [hF,ha]
        simp only [strip,unmark_mark,Option.getD_some,←PCMVerifyLoadCode.wire_pair]
        exact hr _ _
      · have hv:RawParser.verify (left w) (right w)=false:=by
          apply Bool.eq_false_of_not_eq_true
          intro hval
          exact hR' (verify_true_marked hval).2
        simp [hL,Bool.eq_false_of_not_eq_true hR',verifyPair,hv]
    · have hv:RawParser.verify (left w) (right w)=false:=by
        apply Bool.eq_false_of_not_eq_true
        intro hval
        exact hL (verify_true_marked hval).1
      simp [Bool.eq_false_of_not_eq_true hL,verifyPair,hv]
  rw [he] at h
  exact h

#print axioms validMark_rep
#print axioms prepared_rep
#print axioms verify_of_prepared
end ATG.PaperII.PCMVerifyPreparedReduction
