import PaperIIPCMVerifyLexNative
import PaperIIPCMVerifyEncodedComplete
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMVerifyFull
open PaperI.Native PaperI.NativeSATClauseRun
open PCMKernelClosure PCMClocked
open PCMVerifyLoadCode (wire wire_pair)
open PCMVerifyLexSemantics (scanMode scanMode_initial)
open PCMVerifyPreparedFit (routine)

def grammarGuard (w : Word) : Bool :=
    scanMode (right w) 0 && decisionRaw routine w

theorem guard_rep : BRep grammarGuard := by
  have hG:=PCMBooleanComp.boolComp (fun w=>scanMode w 0) right
    PCMVerifyLexNative.grammar_rep PCMRight.right_rep
  exact PCMConjunctionFull.conjunction _ _ hG (decisionRaw_rep routine)

/-- This checks the actual prepared native verifier on all raw formula
bodies. It uses the independently verified finite native grammar DFA
before the native width/SAT verifier; malformed raw formula bodies cannot
get accepted even if the inner trial code would have accepted an invalid
token history. -/
theorem guard_exact (a F : Word) :
    grammarGuard (wire a F)=RawParser.verify (mark F) (mark a) := by
  unfold grammarGuard
  rw [wire_pair,right_pair,←wire_pair]
  by_cases h:scanMode F 0=true
  · obtain ⟨f,hf⟩:=(scanMode_initial F).mp h
    have hF:formulaBits f=F:=List.append_cancel_right hf
    rw [←hF]
    have he:scanMode (formulaBits f) 0=true:=hF.symm ▸ h
    rw [he,Bool.true_and,PCMVerifyEncodedComplete.prepared_encoded]
    rfl
  · have hv:RawParser.verify (mark F) (mark a)=false:=by
      apply Bool.eq_false_of_not_eq_true
      intro ht
      obtain ⟨b,hb,f,hf,hsem⟩:=(RawParser.verify_iff _ _).mp ht
      exact h ((scanMode_initial _).mpr ⟨f,hf⟩)
    simp [Bool.eq_false_of_not_eq_true h,hv]

/-- Actual unrestricted native SAT witness verifier kernel, on the
original marked arguments and actual pair parser semantics. Both
original markers, exact native lexical guard, actual unary assignment
load, real width/SAT scan, and original pair wire transformation are
proved; no new representation premise. -/
theorem verify : BRep verifyPair := by
  obtain ⟨r,hr⟩:=guard_rep
  apply PCMVerifyPreparedReduction.verify_of_prepared r
  intro a F
  change decisionValue r (mark (wire a F))=_
  rw [hr,guard_exact]

#print axioms guard_rep
#print axioms guard_exact
#print axioms verify
end ATG.PaperII.PCMVerifyFull
