import PaperIIPCMTraceOutputSlice
import PaperIIPCMDecodeOutputLink
import PaperIIPCMDecodeStateLink
import PaperIIPCMTraceFirstState
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMTraceFinalOutput
open PaperI.Native PCMKernelClosure PCMRecordFields PCMTraceDims
open PCMTraceOutputSlice PCMDecodeOutputLink PCMDecodeStateLink PCMRecordOutputShape

/-- On the original supplied packed and successfully decoded search
trace, the actual native dynamic payload projection yields the exact
configuration output, not a separately supplied claimed answer. -/
theorem payload_decoded (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (C:List Config) (default:Config) (h:unpackTrace .search q F.length T w=some (R,Z))
    (hc:decodeList (decodeWire .search q F.length T) Z=some C) (hi:i≤T):
    payload (data q F T w i)=(C.getD i default).output ∧ shape (data q F T w i)=true :=by
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hZlen:Z.length=T+1:=((listCodec_good _ _ _).mp hg.2).1
  let z:=Z.getD i (encodeWire .search q F.length T (initial .search none T))
  have hz:decodeWire .search q F.length T z=some (C.getD i default):=
    (decodeList_get _ _ _ hc).2 i (by omega) _ _
  obtain ⟨l,hl,hLen,hPad,hOut⟩:=decodeWire_output hz
  have hInput:outputInput (data q F T w i)=
      pairRaw (List.replicate (T+1) true) (ConePack.encode [z.outLength,z.outBits]):=
    (fields_exact q F T i w R Z h hi).2.2
  constructor
  · unfold payload
    rw [hInput,output_payload_exact _ _ _ l (by simpa using hl) (by simpa using hLen),hOut]
  · unfold shape
    rw [hInput,outputShape_exact]
    exact ⟨l,by simpa using hl,by simpa using hLen,by simpa using hPad⟩

def lastPayload : Word→Word:=fun w=>payload (PCMTraceFirstState.lastInput w)
theorem lastPayload_rep : WRep lastPayload:=
  PCMWordCompFull.wordComp payload PCMTraceFirstState.lastInput payload_rep PCMTraceFirstState.lastInput_rep

def lastShape : Word→Bool:=fun w=>shape (PCMTraceFirstState.lastInput w)
theorem lastShape_rep : BRep lastShape:=
  PCMBooleanComp.boolComp shape PCMTraceFirstState.lastInput shape_rep PCMTraceFirstState.lastInput_rep

theorem lastPayload_exact (q:Nat) (F:Word) (T j:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (C:List Config) (default:Config) (h:unpackTrace .search q F.length T w=some (R,Z))
    (hc:decodeList (decodeWire .search q F.length T) Z=some C) :
    lastPayload (data q F T w j)=(C.getD T default).output ∧ lastShape (data q F T w j)=true :=by
  unfold lastPayload lastShape
  rw [PCMTraceFirstState.last_exact]
  exact payload_decoded q F T T w R Z C default h hc (by omega)

def markOK (w:Word):Bool:=mark (strip w)==w
theorem markOK_rep : BRep markOK:=by
  have hM:=PCMWordCompFull.wordComp _ strip PCMMarker.marker_rep PCMStrip.strip_rep
  have hP:=PCMPairFull.pair _ id hM PCMIdentity.identity_rep
  simpa [markOK,eqPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hP

theorem markOK_exact (w:Word):markOK w=true ↔ (unmark w).isSome=true:=by
  constructor
  · intro h
    have he:mark (strip w)=w:=beq_iff_eq.mp h
    rw [←he,unmark_mark]
    rfl
  · intro h
    obtain ⟨r,hr⟩:=Option.isSome_iff_exists.mp h
    have he:=unmark_exact hr
    simp [markOK,strip,hr,he,unmark_mark]

def lastMarked (w:Word):Bool:=markOK (lastPayload w)
theorem lastMarked_rep : BRep lastMarked:=
  PCMBooleanComp.boolComp markOK lastPayload markOK_rep lastPayload_rep

def lastRaw (w:Word):Word:=strip (lastPayload w)
theorem lastRaw_rep:WRep lastRaw:=PCMWordCompFull.wordComp strip lastPayload PCMStrip.strip_rep lastPayload_rep

/-- Numeric firstAccept's raw marked output is recovered from the
actual final configuration, independently of any clock-degree list. -/
theorem lastRaw_exact (q:Nat) (F:Word) (T j:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (C:List Config) (default:Config) (h:unpackTrace .search q F.length T w=some (R,Z))
    (hc:decodeList (decodeWire .search q F.length T) Z=some C) :
    lastMarked (data q F T w j)=true ↔
      ∃ raw,unmark (C.getD T default).output=some raw ∧ lastRaw (data q F T w j)=raw :=by
  have hOut:=(lastPayload_exact q F T j w R Z C default h hc).1
  unfold lastMarked lastRaw
  rw [hOut,markOK_exact]
  constructor
  · intro he
    obtain ⟨raw,hr⟩:=Option.isSome_iff_exists.mp he
    exact ⟨raw,hr,by unfold strip;rw [hr];rfl⟩
  · rintro ⟨raw,hr,_⟩
    rw [hr]
    rfl

#print axioms payload_decoded
#print axioms lastPayload_rep
#print axioms lastPayload_exact
#print axioms lastMarked_rep
#print axioms lastRaw_rep
#print axioms lastRaw_exact
end ATG.PaperII.PCMTraceFinalOutput
