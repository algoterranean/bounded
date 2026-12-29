import PaperIICanonicalClockNative
import PaperIISourceCNComplete
import PaperIIControllerWordOps
namespace ATG.PaperII.NativePaidClock2462
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open CanonicalClockNative (U)
open SourceNativeEnv SourceUniformFormation SourceRecRemaining
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open Loader
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def paidInput (w:Word):Word:=CanonicalClockNative.cappedInput
  (pairRaw (ConePack.encode [nth 0 w,nth 1 w++[true]]) (nth 2 w))
theorem paid_input_rep:WRep paidInput:=by
  have hsucc:WRep (fun w=>nth 1 w++[true]):=
    PCMWordCompFull.wordComp mark (nth 1) PCMMarker.marker_rep (nth_rep 1)
  have hp:WRep (packFields [nth 0,fun w=>nth 1 w++[true]]):=by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact nth_rep 0
    · exact hsucc
  exact wordComp CanonicalClockNative.cappedInput (fun w=>pairRaw (packFields [nth 0,fun w=>nth 1 w++[true]] w) (nth 2 w)) CanonicalClockNative.cappedInput_rep (PCMPairFull.pair (packFields [nth 0,fun w=>nth 1 w++[true]]) (nth 2) hp (nth_rep 2))

theorem paid_input_exact (b t d:Nat):
    paidInput (ConePack.encode [U b,U t,U d]) =
      encodeEnv (extend d (CanonicalClockFormed.arg b (t+1))) :=by
  unfold paidInput
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  change CanonicalClockNative.cappedInput (pairRaw (ConePack.encode [U b,U t++[true]]) (U d))=_
  have h:U t++[true]=U (t+1):=by simp [U,List.replicate_succ']
  rw [h,CanonicalClockNative.cappedInput_exact]

/-- A real native polynomial-time test on explicitly paid unary candidates,
even at variable degree. It rejects every earlier candidate and accepts
exactly the full historical clock. This permits a lazy unary increment
search rather than a full variable exponentiation circuit. -/
theorem exact_paid_clock_test :
    ∃ f:Word→Bool,BRep f ∧ ∀ b t d,1≤b→
      (f (ConePack.encode [U b,U t,U d])=true ↔ t=b^d):=by
  obtain ⟨g,hg,he⟩:=code_uniform (kernels SourceCNComplete.recursion_native) CanonicalClockFormed.clockCode
  let G:Word→Word:=fun w=>g (paidInput w)
  have hG:WRep G:=wordComp g paidInput hg paid_input_rep
  let f:Word→Bool:=ControllerWordOps.eq G (nth 1)
  have hf:BRep f:=ControllerWordOps.eq_rep _ _ hG (nth_rep 1)
  refine ⟨f,hf,?_⟩
  intro b t d hb
  have hx:G (ConePack.encode [U b,U t,U d])=U (PaperI.capped b (t+1) d):=by
    unfold G
    rw [paid_input_exact,he]
    exact CanonicalClockFormed.clockCode_exact b (t+1) d
  unfold f ControllerWordOps.eq
  rw [PCMRecordHeadStep.eqW_exact,hx,nth_encode _ _ (by simp),PaperI.capped_eq b (t+1) d hb (by omega)]
  constructor
  · intro h
    have hh:=congrArg List.length h
    simp only [U,List.length_replicate] at hh
    have ht:min (t+1) (b^d)=t:=by simpa [Nat.min_comm] using hh
    omega
  · rintro rfl
    simp

#print axioms paid_input_rep
#print axioms paid_input_exact
#print axioms exact_paid_clock_test
end
end ATG.PaperII.NativePaidClock2462
