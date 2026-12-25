import PaperIIPCMRecordEnvelope
import PaperIIPCMRecordEnvelopeBaseExact
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordEnvelopeExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHot PCMRecordHeadStep PCMRecordTapeStep
open PCMRecordTapeCells PCMRecordCompose PCMRecordCanonical PCMRecordTransition
open PCMRecordSelection PCMRecordMeasuredRule PCMRecordEnvelope PCMIndexFull ConePack

theorem env_field_exact (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c)
    (hd:LocalShape k C.q F.length T d) (hs:c.state<C.q) (j:Nat) (hj:j<7+4*tapes k):
    localField k j (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=
      fieldAt C.q F.length T (actualRule k C F c) c d j := by
  match j with
  | 0=>exact env_cap _ _ _ _ _ _ _
  | 1=>exact env_rank_new _ _ _ _ _ _ _ hd
  | 2=>exact env_selected _ _ _ _ _ _ _ hp hc hs
  | 3=>exact env_before _ _ _ _ _ _ _ _ (by omega)
  | 4=>exact env_after _ _ _ _ _ _ _ _ (by omega)
  | 5=>exact nth_encode _ _ (by simp)
  | 6=>exact nth_encode _ _ (by simp)
  | j+7=>
    have hi:j/4<tapes k:=by omega
    have hm:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
    rcases hm with hm|hm|hm|hm
    · simp only [localField,fieldAt,hm]
      rw [env_before _ _ _ _ _ _ _ _ (by omega),measurement_head]
    · simp only [localField,fieldAt,hm]
      rw [env_after _ _ _ _ _ _ _ _ (by omega),measurement_head]
    · simp only [localField,fieldAt,hm]
      rw [env_before _ _ _ _ _ _ _ _ (by omega),measurement_cells]
    · simp only [localField,fieldAt,hm]
      rw [env_after _ _ _ _ _ _ _ _ (by omega),measurement_cells]

theorem env_localRecord_exact (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c)
    (hd:LocalShape k C.q F.length T d) (hs:c.state<C.q):
    localRecordFromEnv k (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=
      canonicalRecord k C.q F.length T (actualRule k C F c) c d := by
  unfold localRecordFromEnv packFields canonicalRecord
  apply congrArg encode
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_ofFn]
    exact env_field_exact _ _ _ _ _ _ _ hp hc hd hs i (by simpa using hi)

theorem env_live_correct (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c)
    (hd:LocalShape k C.q F.length T d) (hs:c.state<C.q):
    liveCheck k (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=true ↔
      d=step k (some C) F c := by
  rw [liveCheck,env_localRecord_exact _ _ _ _ _ _ _ hp hc hd hs]
  have hr:rowOK k C.q (actualRule k C F c)=true:=(rowOK_iff _ _ _).mpr (actualRule_legal hp hs (scannedWork_good _ _ _ _ _ hc))
  rw [selectedStep_applyRow _ _ _ _ _ _ _ hr hc hd]
  simp [step,hs]

end ATG.PaperII.PCMRecordEnvelopeExact

#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_field_exact
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_localRecord_exact
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_live_correct
