import PaperIIPCMRecordEnvelopeBase
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordEnvelopeExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHot PCMRecordHeadStep PCMRecordTapeStep
open PCMRecordTapeCells PCMRecordCompose PCMRecordCanonical PCMRecordTransition
open PCMRecordSelection PCMRecordMeasuredRule PCMRecordEnvelope PCMIndexFull ConePack

theorem env_before (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config) (j:Nat)
    (hj:j<4+2*tapes k):
    beforeField j (envelope k q T F table c d)=measurementField q T F c table j := by
  unfold beforeField envelope
  rw [nth_encode _ _ (by simp)]
  exact measurement_nth _ _ _ _ _ _ _ hj

theorem env_after (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config) (j:Nat)
    (hj:j<4+2*tapes k):
    afterField j (envelope k q T F table c d)=measurementField q T F d table j := by
  unfold afterField envelope
  rw [nth_encode _ _ (by simp)]
  exact measurement_nth _ _ _ _ _ _ _ hj

theorem env_live (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config)
    (hc:LocalShape k q F.length T c):
    liveState (envelope k q T F table c d)=decide (c.state<q) := by
  have hb:oldState (envelope k q T F table c d)=oneHot (q+2) c.state:=env_before _ _ _ _ _ _ _ _ (by omega)
  have hh:c.state<q+2:=by have :=hc.state;omega
  have hlen (j:Nat):(oldPlus j (envelope k q T F table c d)).length=c.state+j:=by
    unfold oldPlus oldStateIndex hotUnary
    rw [hb,oneHot_findIdx hh]
    simp
  have he (j:Nat):lengthW (oldPlus j) oldWidthWord (envelope k q T F table c d)=true ↔ c.state+j=q+2 := by
    rw [lengthW_exact,hlen]
    change c.state+j=(oldState _).length ↔ _
    rw [hb,oneHot_length]
  by_cases hs:c.state<q
  · have h1:lengthW (oldPlus 1) oldWidthWord (envelope k q T F table c d)=false:=
      Bool.eq_false_iff.mpr (fun h=>by have :=(he 1).mp h;omega)
    have h2:lengthW (oldPlus 2) oldWidthWord (envelope k q T F table c d)=false:=
      Bool.eq_false_iff.mpr (fun h=>by have :=(he 2).mp h;omega)
    simp [liveState,h1,h2,hs]
  · have hq:c.state=q∨c.state=q+1:=by have :=hc.state;omega
    rcases hq with hq|hq
    · have h2: lengthW (oldPlus 2) oldWidthWord (envelope k q T F table c d)=true:=(he 2).mpr (by omega)
      simp [liveState,h2,hs]
    · have h1:lengthW (oldPlus 1) oldWidthWord (envelope k q T F table c d)=true:=(he 1).mpr (by omega)
      simp [liveState,h1,hs]

theorem env_cap (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config):
    capFromRank (envelope k q T F table c d)=beBits (width q) (q+1) := by
  unfold capFromRank capIndex oldState
  rw [env_before _ _ _ _ _ _ _ _ (by omega)]
  change lookup (pairRaw (predWord (oneHot (q+2) c.state)) (nth 4 (envelope k q T F table c d)))=_
  unfold envelope
  rw [nth_encode _ _ (by simp)]
  change lookup (pairRaw (predWord (oneHot (q+2) c.state)) (encode (rankRows q)))=_
  rw [lookup_encoded,predWord_tail,List.length_tail,oneHot_length]
  have he:q+2-1=q+1:=by omega
  rw [he]
  simp [rankRows,List.getElem?_map,List.getElem?_range (by omega : q+1<q+2)]

theorem env_rank_new (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config)
    (hd:LocalShape k q F.length T d):
    rankAtNew (envelope k q T F table c d)=beBits (width q) d.state := by
  unfold rankAtNew
  rw [env_after _ _ _ _ _ _ _ _ (by omega)]
  change rankAt (pairRaw (oneHot (q+2) d.state) (nth 4 (envelope k q T F table c d)))=_
  unfold envelope
  rw [nth_encode _ _ (by simp)]
  exact rankAt_exact _ _ (by have :=hd.state;omega)

theorem env_selected (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c) (hs:c.state<C.q):
    selectedRuleEnv k (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=
      codeRecord C.q (actualRule k C F c) := by
  unfold selectedRuleEnv envelope
  rw [nth_encode _ _ (by simp)]
  exact measured_actualRule _ _ _ _ _ _ hp hc hs

end ATG.PaperII.PCMRecordEnvelopeExact

#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_before
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_after
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_live
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_cap
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_rank_new
#print axioms ATG.PaperII.PCMRecordEnvelopeExact.env_selected
