import PaperIIPCMEventRoundTrip

/-! A successful literal PCM payload decode has an exact canonical
re-encoding of the original bytes. No normalization of an alternate
or malformed witness is used in the verifier. -/
namespace ATG.PaperII.PCMPayloadRoundTrip
open PaperI.Native PCMNativeCert PCMChecker PCMCheckerWord ConePack
open PCMEventRoundTrip
set_option maxHeartbeats 500000

theorem decodeCertList_sound {ls:List Word}{cs:List Cert}
    (h:decodeCertList ls=some cs):cs.map encodeCert=ls :=by
  induction ls generalizing cs with
  | nil=>
    simp [decodeCertList] at h
    subst cs
    rfl
  | cons w ls ih=>
    cases hw:decodeCert w with
    | none=>simp [decodeCertList,hw,Bind.bind,Option.bind] at h
    | some c=>
      cases ht:decodeCertList ls with
      | none=>simp [decodeCertList,hw,ht,Bind.bind,Option.bind] at h
      | some ds=>
        simp [decodeCertList,hw,ht,Bind.bind,Option.bind] at h
        subst cs
        simp [decodeCert_sound hw,ih ht]

theorem decodePayload_sound {w:Word}{p:Payload}
    (h:decodePayload w=some p):encodePayload p=w :=by
  unfold decodePayload at h
  cases he:decode w with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some ls=>
    simp only [he,Bind.bind,Option.bind] at h
    split at h
    · rename_i ls r a b c raw
      have he':decode w=some [r,a,b,c,raw]:=he
      cases ha:decode a with
      | none=>simp [ha,Bind.bind,Option.bind] at h
      | some als=>
        cases has:decodeCertList als with
        | none=>simp [ha,has,Bind.bind,Option.bind] at h
        | some as=>
          cases hb:decodeCert b with
          | none=>simp [ha,has,hb,Bind.bind,Option.bind] at h
          | some bc=>
            cases hc:decode c with
            | none=>simp [ha,has,hb,hc,Bind.bind,Option.bind] at h
            | some cls=>
              cases hcs:decodeCertList cls with
              | none=>simp [ha,has,hb,hc,hcs,Bind.bind,Option.bind] at h
              | some cs=>
                simp [ha,has,hb,hc,hcs,Bind.bind,Option.bind] at h
                subst p
                simp [encodePayload,decodeCertList_sound has,decodeCert_sound hb,
                  decodeCertList_sound hcs,decode_sound _ _ ha,decode_sound _ _ hc,decode_sound _ _ he']
    · contradiction

theorem payload_iff (w:Word)(p:Payload):
    decodePayload w=some p ↔ encodePayload p=w :=by
  constructor
  · exact decodePayload_sound
  · intro h
    rw [←h]
    exact decodePayload_complete p

#print axioms decodeCertList_sound
#print axioms decodePayload_sound
#print axioms payload_iff
end ATG.PaperII.PCMPayloadRoundTrip
