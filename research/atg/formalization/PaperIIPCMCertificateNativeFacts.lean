import PaperIIPCMCertificateNativeCore
import PaperIIPCMTraceFirstDecoded
import PaperIIPCMDecodeStateLink
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCertificateNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal ConePack
open PCMRecordHeadStep PCMTraceDims PCMConditionalWord PCMTraceFinalOutput
open PCMTraceFirstState PCMTraceStateAt PCMCodeShape PCMEnum PCMNativeCert PCMClocked PCMNumericTrace
open PCMConflictVerifier

def RowsExact (rows:Kind→Word→Bool):Prop :=
  ∀ k E F c,rows k (rawInput E F c)=(checkedRows k E F c).isSome

/-- Exactly the physical E,F,time,trace metadata used by the actual
original trace validator. Only asserted for a genuine parsed code and
a marked input. -/
def DataExact :Prop :=
  ∀ k E F C raw c,parseMarked k E=some C → unmark F=some raw →
    dataOf (rawInput E F c)=data C.q raw (tau c) c.trace 0

theorem fromRoutine_exact (r:Routine) (F:Word) (c:Cert):
    fromRoutine (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=rawInput r.code F c:=by
  let w:=encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c]
  have h0:nth 0 w=encodeRoutine r:=nth_encode _ _ (by simp)
  have h1:nth 1 w=F:=nth_encode _ _ (by simp)
  have h2:nth 2 w=PCMCheckerWord.encodeCert c:=nth_encode _ _ (by simp)
  have hc:nth 0 (encodeRoutine r)=r.code:=nth_encode _ _ (by simp)
  change fromRoutine w=_
  simp [fromRoutine,packFields,h0,h1,h2,hc,rawInput]

theorem raw_field_exact (E F:Word) (c:Cert):
    nth 0 (rawInput E F c)=E ∧ nth 1 (rawInput E F c)=F ∧
    timeField (rawInput E F c)=c.time:=by
  let w:=rawInput E F c
  have h0:nth 0 w=E:=nth_encode _ _ (by simp)
  have h1:nth 1 w=F:=nth_encode _ _ (by simp)
  have h2:nth 2 w=PCMCheckerWord.encodeCert c:=nth_encode _ _ (by simp)
  have ht:nth 0 (PCMCheckerWord.encodeCert c)=c.time:=nth_encode _ _ (by simp)
  change nth 0 w=E ∧ nth 1 w=F ∧ timeField w=_
  simp [h0,h1,timeField,h2,ht]

theorem inputOK_exact (k:Kind) (E F:Word) (c:Cert):
    inputOK k (rawInput E F c)=((parseMarked k E).isSome && (unmark F).isSome):=by
  obtain ⟨h0,h1,_⟩:=raw_field_exact E F c
  unfold inputOK
  rw [h0,h1,PCMCodeCap.parseFlag_eq]
  have hm:markOK F=(unmark F).isSome:=Bool.eq_iff_iff.mpr (markOK_exact F)
  rw [hm]

theorem checkedRoutine_exact (rows:Kind→Word→Bool) (hr:RowsExact rows)
    (k:Kind) (r:Routine) (F:Word) (c:Cert):
    checkedRoutine rows k (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=
      (fullLast k r.code F r.degree c).isSome:=by
  unfold checkedRoutine
  rw [fromRoutine_exact,hr,show PCMFullClockAggregate.clockCheck (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=
      exactClock F r.degree c from PCMFullClockAggregate.clockCheck_exact r F c]
  unfold fullLast
  cases h:exactClock F r.degree c
  · simp [h]
  · cases hh:checkedRows k r.code F c <;> simp [h,hh,Bind.bind,Option.bind]

/-- Projection of successful checkedRows to original actual packed
wire list and original decodeList, used below for exact final output. -/
theorem unpack_of_rows {k:Kind} {E F:Word} {c:Cert} {C:Code} {cs:List Config}
    (h:checkedRows k E F c=some (C,cs)):
    ∃ raw R Z,parseMarked k E=some C ∧ unmark F=some raw ∧
      unpackTrace k C.q raw.length (tau c) c.trace=some (R,Z) ∧
      decodeList (decodeWire k C.q raw.length (tau c)) Z=some cs:=by
  unfold checkedRows at h
  cases he:parseMarked k E with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some C' =>
    cases hf:unmark F with
    | none=>simp [he,hf,Bind.bind,Option.bind] at h
    | some raw=>
      cases hu:unpackTrace k C'.q raw.length (tau c) c.trace with
      | none=>simp [he,hf,hu,Bind.bind,Option.bind] at h
      | some p=>
        obtain ⟨R,Z⟩:=p
        cases hv:checkWireTrace k E F (tau c) R Z
        · simp [he,hf,hu,hv,Bind.bind,Option.bind] at h
        · cases hd:decodeList (decodeWire k C'.q raw.length (tau c)) Z with
          | none=>simp [he,hf,hu,hv,hd,Bind.bind,Option.bind] at h
          | some cs'=>
            simp [he,hf,hu,hv,hd,Bind.bind,Option.bind] at h
            obtain ⟨rfl,rfl⟩:=h
            exact ⟨raw,R,Z,rfl,rfl,hu,hd⟩

theorem finalAccept_exact (H:DataExact) {k:Kind} {E F:Word} {c:Cert} {C:Code} {cs:List Config}
    (h:checkedRows k E F c=some (C,cs)):
    finalAccept k (rawInput E F c)=((cs.getD (tau c) (initial k (some C) (tau c))).state==C.q):=by
  obtain ⟨raw,R,Z,hC,hF,hU,hD⟩:=unpack_of_rows h
  unfold finalAccept
  rw [H _ _ _ _ _ _ hC hF,last_exact]
  apply Bool.eq_iff_iff.mpr
  rw [terminal_exact k true C.q raw (tau c) (tau c) c.trace R Z hU (by omega)]
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp hU
  have hZlen:Z.length=tau c+1:=((listCodec_good _ _ _).mp hg.2).1
  have hz:decodeWire k C.q raw.length (tau c)
      (Z.getD (tau c) (encodeWire k C.q raw.length (tau c) (initial k none (tau c))))=
      some (cs.getD (tau c) (initial k (some C) (tau c))) :=
    (PCMDecodeStateLink.decodeList_get _ _ _ hD).2 _ (by omega) _ _
  have hs:=PCMDecodeStateLink.decodeWire_state hz
  rw [hs]
  simp

theorem outputWord_exact (H:DataExact) {E F:Word} {c:Cert} {C:Code} {cs:List Config}
    (h:checkedRows .search E F c=some (C,cs)):
    outputWord (rawInput E F c)=(cs.getD (tau c) (initial .search (some C) (tau c))).output:=by
  obtain ⟨raw,R,Z,hC,hF,hU,hD⟩:=unpack_of_rows h
  rw [outputWord,H _ _ _ _ _ _ hC hF]
  exact (lastPayload_exact C.q raw (tau c) 0 c.trace R Z cs _ hU hD).1

theorem firstAcceptBool_exact (H:DataExact) {E F:Word} {c:Cert} {C:Code} {cs:List Config}
    (h:checkedRows .search E F c=some (C,cs)):
    firstAcceptBool (rawInput E F c)=
      (decide (0<tau c) &&
       (List.range (tau c)).all (fun i=>(cs.getD i (initial .search (some C) (tau c))).state<C.q) &&
       ((cs.getD (tau c) (initial .search (some C) (tau c))).state==C.q)):=by
  obtain ⟨raw,R,Z,hC,hF,hU,hD⟩:=unpack_of_rows h
  unfold firstAcceptBool
  rw [H _ _ _ _ _ _ hC hF]
  apply Bool.eq_iff_iff.mpr
  rw [PCMTraceFirstDecoded.firstTerminal_decoded .search true C.q raw (tau c) c.trace 0 R Z cs (initial .search (some C) (tau c)) hU hD]
  simp [Bool.and_eq_true,List.all_eq_true,and_assoc]

#print axioms fromRoutine_exact
#print axioms raw_field_exact
#print axioms inputOK_exact
#print axioms checkedRoutine_exact
#print axioms unpack_of_rows
#print axioms finalAccept_exact
#print axioms outputWord_exact
#print axioms firstAcceptBool_exact
end ATG.PaperII.PCMCertificateNative
