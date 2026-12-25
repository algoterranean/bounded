import PaperIIConventionalSDWords
import PaperIConventionalNativeComposition
import PaperIIPCMVerifyFull
import PNP.Complexity.ForwardNP.Reduce

/-! The genuine native CNF SAT language is in the repository's
conventional NP: its complete native verifier, exact self-delimiting
input decoder, and checked native→single-tape simulation combine with
the axiom-free self-delimiting verifier characterization. -/
set_option maxHeartbeats 750000
namespace ATG.PaperII.ConventionalNPBridge
open ATG.PaperII PaperI.Native Loader PCMKernelClosure PCMWordCompFull
open PNP.Strings PNP.Complexity PNP.TM PNP.Problems
open PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open PCMClosure PCMClockedChecker PCMClocked PCMEnum
open ConventionalSDWords

def sdPair (w:Word):Word:=pairRaw (mark (bits false 0 w)) (mark (bits true 0 w))
theorem sdPair_rep:WRep sdPair:=PCMPairFull.pair _ _
  (wordComp mark (bits false 0) PCMMarker.marker_rep (bits_rep false))
  (wordComp mark (bits true 0) PCMMarker.marker_rep (bits_rep true))

def check (w:Word):Bool:=verifyPair (sdPair w)
theorem check_rep:BRep check:=PCMBooleanComp.boolComp verifyPair sdPair PCMVerifyFull.verify sdPair_rep
theorem check_exact (F a:Word):check (encodeSD F a)=RawParser.verify (mark F) (mark a):=by
  unfold check sdPair verifyPair
  rw [encode_bits,encode_bits,left_pair,right_pair]
  rfl

theorem verify_bound (F a:Word)(h:RawParser.verify (mark F) (mark a)=true):a.length≤F.length:=by
  have hB:=RawParser.verifying_assignment_bound (mark F) (mark a) h
  simp [mark] at hB
  omega

theorem check_inP : inP (fun w=>check w=true):=by
  obtain ⟨r,hr⟩:=check_rep
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine r
  apply PaperI.ConventionalInit.total_native_runner_inP _ E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  exact ⟨t,cs,check F,ht,hfirst,by rwa [hr F] at hfinal,Iff.rfl⟩

theorem nativeSAT_inNP : inNP nativeSATLanguage:=by
  obtain ⟨n,M,hM,hP⟩:=check_inP
  apply inNP_verifier_sd_to_inNP
  refine ⟨n,M,[0,1],hP,?_⟩
  intro F
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,by simpa [PNP.Complexity.Polynomial.eval] using verify_bound F a ha,?_⟩
    apply (hM (encodeSD F a)).2.mpr
    rw [check_exact]
    exact ha
  · rintro ⟨a,_,ha⟩
    refine ⟨a,?_⟩
    have h:check (encodeSD F a)=true:=(hM (encodeSD F a)).2.mp ha
    rwa [check_exact] at h

theorem conventional_PeqNP_implies_nativeSAT_inP (h:PeqNP):inP nativeSATLanguage:=
  h _ nativeSAT_inNP

#print axioms sdPair_rep
#print axioms check_rep
#print axioms check_exact
#print axioms verify_bound
#print axioms check_inP
#print axioms nativeSAT_inNP
#print axioms conventional_PeqNP_implies_nativeSAT_inP
end ATG.PaperII.ConventionalNPBridge
