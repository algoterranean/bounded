import PaperIIPCMVerifyFull
import PaperIIPCMListCountFull
import PaperIIPCMRecordSlices

namespace ATG.PaperII.NativePack2462
open PaperI.Native PCMKernelClosure 
open PCMWordCompFull ConePack
open PCMRecordLocal
set_option maxHeartbeats 1800000
abbrev U (k : Nat) : Word := List.replicate k true
abbrev WF := Word → Word
abbrev BF := Word → Bool

def markGuard (w : Word) : Bool := mark (strip w)==w
theorem markGuard_rep : BRep markGuard := by
  have hM:=PCMWordCompFull.wordComp _ strip PCMMarker.marker_rep PCMStrip.strip_rep
  have hP:=PCMPairFull.pair _ id hM PCMIdentity.identity_rep
  simpa [markGuard,eqPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hP

def legal (w : Word) : Bool := (RawParser.parse w).isSome

theorem legal_rep : BRep legal := by
  have hm := PCMBooleanComp.boolComp (fun w => PCMVerifyLexSemantics.scanMode w 0) strip
    PCMVerifyLexNative.grammar_rep PCMStrip.strip_rep
  have h := PCMConjunctionFull.conjunction _ _ markGuard_rep hm
  have he : (fun w => markGuard w && PCMVerifyLexSemantics.scanMode (strip w) 0) = legal := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,legal,Option.isSome_iff_exists]
    constructor
    · rintro ⟨hmark,hgram⟩
      have he := (PCMVerifyLexSemantics.scanMode_initial _).mp hgram
      obtain ⟨f,hf⟩ := he
      have hme : mark (strip w) = w := beq_iff_eq.mp hmark
      exact ⟨f, (RawParser.parse_iff _ _).mpr (hf.trans hme)⟩
    · rintro ⟨f,hf⟩
      have he := RawParser.parse_sound hf
      let a : Word := (f.map encodeClause).flatten
      have hw : mark a = w := he
      rw [←hw]
      constructor
      · simp [markGuard,strip,unmark_mark]
      · apply (PCMVerifyLexSemantics.scanMode_initial _).mpr
        refine ⟨f,?_⟩
        have hs : strip (mark a)=a := by simp [strip,unmark_mark]
        rw [hs]
        rfl
  rwa [he] at h

#print axioms legal_rep
end ATG.PaperII.NativePack2462
