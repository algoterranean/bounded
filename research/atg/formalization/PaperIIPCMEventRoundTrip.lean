import PaperIIPCMEventInputs
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMEventRoundTrip
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack PCMCheckerWord PCMNativeCert PCMLiteralLearner

theorem decodeCert_sound {w:Word}{c:Cert}(h:decodeCert w=some c):encodeCert c=w :=by
  unfold decodeCert at h
  cases he:decode w with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some ls=>
    simp only [he,Bind.bind,Option.bind] at h
    split at h
    · rename_i ls t d z cl
      cases hc:decode cl with
      | none=>simp [hc] at h
      | some cs=>
        simp [hc] at h
        subst c
        have hls:decode w=some [t,d,z,cl]:=he
        simp [encodeCert,decode_sound _ _ hc,decode_sound _ _ hls]
    · contradiction

theorem decodeConflict_sound {w:Word}{c:ConflictData}(h:decodeConflict w=some c):encodeConflict c=w :=by
  unfold decodeConflict at h
  cases he:decode w with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some ls=>
    simp only [he,Bind.bind,Option.bind] at h
    split at h
    · rename_i ls r j m F b s q t
      cases hs:decodeCert s <;> cases hq:decodeCert q <;> cases ht:decodeCert t <;>
        simp [hs,hq,ht,Bind.bind,Option.bind] at h
      subst c
      have hls:decode w=some [r,j,m,F,b,s,q,t]:=he
      simp [encodeConflict,decodeCert_sound hs,decodeCert_sound hq,decodeCert_sound ht,decode_sound _ _ hls]
    · contradiction

theorem conflict_indices_exact {p:Word}{c:ConflictData}(h:decodeConflict p=some c):
    nth 0 p=c.r ∧ nth 1 p=c.j ∧ nth 2 p=c.m :=by
  rw [←decodeConflict_sound h]
  exact ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

#print axioms decodeCert_sound
#print axioms decodeConflict_sound
#print axioms conflict_indices_exact
end ATG.PaperII.PCMEventRoundTrip
