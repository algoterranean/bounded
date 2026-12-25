import PaperIIPCMTraceFirstDecoded
import PaperIICanonicalBounded
import PaperIIPCMGateWord
/-! Actual bounded first-terminal time extraction from a supplied full
chronological trace, including the no-terminal default. The native
machine counts real earlier-live rows, not alleged elapsed data. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
namespace ATG.PaperII.CanonicalTimeNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMTraceDims
open PCMTraceFirstState PCMTraceStateAt PCMRecordCompose
open PCMWordCompFull (wordComp)
open CanonicalRecords SourceModel FairProducer
open Loader (Legal markedCode serialize_exact makeChain_getD_at)

def timeWord (k : Kind) (w : Word) : Word :=
  if terminalAt k false (lastInput w) then PCMFlagsFull.tally (flags k w) else []

theorem timeWord_rep (k : Kind) : WRep (timeWord k) := by
  let f := fun w => terminalAt k false (lastInput w)
  have hf : BRep f := PCMBooleanComp.boolComp _ _ (terminalAt_rep k false) lastInput_rep
  have ht := wordComp PCMFlagsFull.tally (flags k) PCMFlagsFull.count_rep (flags_rep k)
  have h := wordComp PCMGateWord.gateWord _
    PCMGateWord.gateWord_rep (ProducerClockFields.append_rep _ _ (PCMBoolWordFull.boolWord _ hf) ht)
  have he : (fun w => PCMGateWord.gateWord (asBit (f w) ++ PCMFlagsFull.tally (flags k w)))=timeWord k := by
    funext w
    unfold timeWord f
    cases h : terminalAt k false (lastInput w) <;> simp [h,asBit,PCMGateWord.gateWord]
  rw [he] at h
  exact h

theorem canonical_unpack (A : Code) (F : Word) (B : Nat) (hA : Legal .decision A) :
    unpackTrace .decision A.q F.length B (traceWord A F B)=some
      (rankRows A.q,(records A F B).map (encodeWire .decision A.q F.length B)) := by
  apply unpackTrace_exact.mpr
  refine ⟨⟨rankRows_packable _,?_⟩,rfl⟩
  rw [listCodec_good]
  refine ⟨by simp [records,makeChain_length],?_⟩
  intro w hw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
  have hi' : i<(records A F B).length := (List.getElem?_eq_some_iff.mp hi).1
  have hj : i≤B := by simp [records,makeChain_length] at hi'; omega
  have he : (records A F B).getD i (initial .decision (some A) B)=c := by
    simp [List.getD_eq_getElem?_getD,hi]
  have hv := checked_trace_inv (serialize_exact .decision A hA) (records_check A F B) i hj
  rw [he] at hv
  exact encodeWire_packable hv hj

theorem live_canonical (A : Code) (F : Word) (B i : Nat) (hA : Legal .decision A) (hi : i≤B) :
    liveAt .decision (data A.q F B (traceWord A F B) i)=true ↔
    (iterate (step .decision (some A) F) (initial .decision (some A) B) i).state<A.q := by
  let c := iterate (step .decision (some A) F) (initial .decision (some A) B) i
  have hg := canonical_unpack A F B hA
  rw [live_exact .decision A.q F B i _ _ _ hg hi]
  have hr : ((records A F B).map (encodeWire .decision A.q F.length B)).getD i
      (encodeWire .decision A.q F.length B (initial .decision none B)) =
      encodeWire .decision A.q F.length B c := by
    unfold records c
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    have hs := makeChain_getD_at (step .decision (some A) F) (initial .decision (some A) B)
      (initial .decision (some A) B) B i hi
    have he := iterate_chain (step .decision (some A) F) (initial .decision (some A) B) i
    rw [←he] at hs
    have hlen : i<(makeChain (step .decision (some A) F) (initial .decision (some A) B) B).length := by
      simp [makeChain_length]; omega
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.map_some,Option.getD_some]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using congrArg (encodeWire .decision A.q F.length B) hs
  rw [hr]
  have hv := iterate_inv .decision A F B i (serialize_exact .decision A hA)
  have hstate : c.state<A.q+2 := by have hh := hv.1; change c.state≤A.q+1 at hh; omega
  have hd : decodeHot (A.q+2) (encodeWire .decision A.q F.length B c).state=some c.state := by
    change decodeHot (A.q+2) (oneHot (A.q+2) c.state)=some c.state
    exact decodeHot_exact.mpr ⟨hstate,rfl⟩
  rw [hd]
  change (∃ s, some c.state=some s ∧ s<A.q) ↔ c.state<A.q
  simp

theorem terminal_canonical (A : Code) (F : Word) (B : Nat) (hA : Legal .decision A) :
    terminalAt .decision false (lastInput (data A.q F B (traceWord A F B) 0))=true ↔
    A.q≤(iterate (step .decision (some A) F) (initial .decision (some A) B) B).state := by
  rw [last_exact]
  let c := iterate (step .decision (some A) F) (initial .decision (some A) B) B
  rw [terminal_exact .decision false A.q F B B _ _ _ (canonical_unpack A F B hA) (by omega)]
  have hr : ((records A F B).map (encodeWire .decision A.q F.length B)).getD B
      (encodeWire .decision A.q F.length B (initial .decision none B)) =
      encodeWire .decision A.q F.length B c := by
    unfold records c
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    have hs := iterate_chain (step .decision (some A) F) (initial .decision (some A) B) B
    have hlen : B<(makeChain (step .decision (some A) F) (initial .decision (some A) B) B).length := by
      simp [makeChain_length]
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.map_some,Option.getD_some]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using congrArg (encodeWire .decision A.q F.length B) hs.symm
  rw [hr]
  have hv := iterate_inv .decision A F B B (serialize_exact .decision A hA)
  have hstate : c.state<A.q+2 := by have hh := hv.1; change c.state≤A.q+1 at hh; omega
  have hd : decodeHot (A.q+2) (encodeWire .decision A.q F.length B c).state=some c.state := by
    change decodeHot (A.q+2) (oneHot (A.q+2) c.state)=some c.state
    exact decodeHot_exact.mpr ⟨hstate,rfl⟩
  rw [hd]
  simp only [Option.some.injEq,exists_eq_left',true_and,Bool.false_eq_true, false_or, true_and]
  change c.state=A.q ∨ c.state=A.q+1 ↔ A.q≤c.state
  omega

#print axioms timeWord_rep
#print axioms canonical_unpack
#print axioms live_canonical
#print axioms terminal_canonical
end ATG.PaperII.CanonicalTimeNative
