import PaperIILiteralStandardSeparation
import PaperIIConventionalNative1068
/-! Reverse standard truth of the identical formed sentence from
actual first-terminal decision and canonical marked records. This
proves equivalence, not merely one direction of SAT correctness. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.LiteralStdEquivalence1068
open PaperI.Native ATG.PaperII Loader CanonicalRecords
open StandardNativeDecision SaturatedSourceHull
open TypedNativeTotal MarkedTypedBridge LiteralNativeSentence LiteralStandardSeparation
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVTextbookLK2 ATG.GrammarVPVUniversalSourceLK
noncomputable section

theorem std_from_native (N:NativeNames)(h:NativeClockedSAT):
    cnSat Std (fun j=>Fin.elim0 j) (literalTotal N):=by
  obtain ⟨A,d,hA,hd,h⟩:=h
  rw [literalTotal,cn_ex]
  refine ⟨codeStr A,?_⟩
  rw [cn_ex]
  refine ⟨d,?_⟩
  rw [cn_and,cn_and,std_valid,std_positive,cn_all]
  refine ⟨?_,hd,?_⟩
  · exact ⟨A,serialize_exact _ _ hA⟩
  intro F
  rw [queryBody,cn_or,cn_neg,std_marked]
  by_cases hm:marked F
  · right
    let raw:=rawOf F
    obtain ⟨t,b,hfirst,hstate,hcorrect⟩:=h raw
    rw [cn_ex]
    refine ⟨t,?_⟩
    rw [cn_ex]
    let z:Car .str:=⟨traceWord A raw t,Or.inr (by simp [traceWord,packTrace,mark])⟩
    refine ⟨z,?_⟩
    rw [cn_ex]
    let w:Car .str:=⟨clockWord (raw.length+2) t d,Or.inr (by simp [clockWord,packClock,mark])⟩
    refine ⟨w,?_⟩
    simp only [verdictBody,cn_or,cn_and,cn_neg,std_terminal,std_sat]
    have hv:typedVerdict (codeStr A) d F t z w b:=by
      refine ⟨hm,A,serialize_exact _ _ hA,?_⟩
      exact verdict_from_first A d raw t b hA hd hfirst hstate
    have hf:StdSAT raw ↔ ∃ a:Car .str,markedVerify F a:=by
      rw [←marked_raw F hm]
      exact (std_marked_sat raw).symm
    cases b
    · right
      refine ⟨hv,?_⟩
      intro hs
      exact Bool.false_ne_true (hcorrect.mpr (hf.mpr hs))
    · left
      exact ⟨hv,hf.mp (hcorrect.mp rfl)⟩
  · exact Or.inl hm

theorem std_literal_iff_native (N:NativeNames):
    cnSat Std (fun j=>Fin.elim0 j) (literalTotal N)↔NativeClockedSAT :=
  ⟨std_literal_native N,std_from_native N⟩

#print axioms std_from_native
#print axioms std_literal_iff_native
end
end ATG.PaperII.LiteralStdEquivalence1068
