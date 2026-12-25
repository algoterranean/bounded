import PaperIIPCMDynamicPayloadSyntax
import PaperIIPCMPayloadRoundTrip

/-! Exact literal five-field payload parsing. Each nested list must
decode and every certificate must decode; default outputs from
projected fields never certify a malformed outer record. -/
namespace ATG.PaperII.PCMDynamicPayloadSyntax
open PaperI.Native PCMKernelClosure PCMRecordFields PCMCheckerWord PCMChecker PCMNativeCert ConePack
open PCMEventFrontExact PCMEventFrontCore PCMDynamicPayloadFields PCMPayloadRoundTrip
set_option maxHeartbeats 500000

theorem list_five (ls:List Word)(h:ls.length=5):
    ∃ r a b c raw:Word,ls=[r,a,b,c,raw] :=by
  cases ls with
  | nil=>simp at h
  | cons r ls=>
    cases ls with
    | nil=>simp at h
    | cons a ls=>
      cases ls with
      | nil=>simp at h
      | cons b ls=>
        cases ls with
        | nil=>simp at h
        | cons c ls=>
          cases ls with
          | nil=>simp at h
          | cons raw ls=>
            have hl:ls=[]:=by simpa using h
            subst ls
            exact ⟨r,a,b,c,raw,rfl⟩

theorem payloadSyntax_some (w:Word):
    payloadSyntax w=true ↔ ∃ p,decodePayload (payload w)=some p :=by
  constructor
  · intro h
    obtain ⟨⟨⟨ha,hm⟩,hb⟩,hc⟩:=by
      simpa only [payloadSyntax,Bool.and_eq_true] using h
    obtain ⟨ls,hL,hd⟩:=(arity_decode 5 (payload w)).mp ha
    obtain ⟨r,a,b,c,raw,rfl⟩:=list_five ls hL
    have henc:encode [r,a,b,c,raw]=payload w:=decode_sound _ _ hd
    have h1:memberWords w=a:=by
      unfold memberWords pfield
      rw [←henc]
      exact nth_encode _ _ (by simp)
    have h2:acceptance w=b:=by
      unfold acceptance pfield
      rw [←henc]
      exact nth_encode _ _ (by simp)
    have h3:failureWords w=c:=by
      unfold failureWords pfield
      rw [←henc]
      exact nth_encode _ _ (by simp)
    rw [h1] at hm
    rw [h2] at hb
    rw [h3] at hc
    obtain ⟨la,hea,hca⟩:=(certListSyntax_exact a).mp hm
    obtain ⟨as,has⟩:=Option.isSome_iff_exists.mp hca
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp ((certSyntax_exact b).mp hb)
    obtain ⟨lc,hec,hcc⟩:=(certListSyntax_exact c).mp hc
    obtain ⟨cs,hcs⟩:=Option.isSome_iff_exists.mp hcc
    exact ⟨⟨r,as,v,cs,raw⟩,by simp [decodePayload,hd,hea,has,hv,hec,hcs,Bind.bind,Option.bind]⟩
  · rintro ⟨p,hp⟩
    have he:encodePayload p=payload w:=decodePayload_sound hp
    have ha:arity 5 (payload w)=true:=by
      rw [←he]
      exact (arity_decode _ _).mpr ⟨_,rfl,decode_complete _⟩
    have h1:memberWords w=encode (p.members.map encodeCert):=by
      unfold memberWords pfield
      rw [←he]
      exact nth_encode _ _ (by simp)
    have h2:acceptance w=encodeCert p.acceptance:=by
      unfold acceptance pfield
      rw [←he]
      exact nth_encode _ _ (by simp)
    have h3:failureWords w=encode (p.failures.map encodeCert):=by
      unfold failureWords pfield
      rw [←he]
      exact nth_encode _ _ (by simp)
    have hm:certListSyntax (memberWords w)=true:=by
      rw [h1,certListSyntax_exact]
      exact ⟨_,decode_complete _,by simp [decodeCertList_complete]⟩
    have hc:certListSyntax (failureWords w)=true:=by
      rw [h3,certListSyntax_exact]
      exact ⟨_,decode_complete _,by simp [decodeCertList_complete]⟩
    have hb:certSyntax (acceptance w)=true:=by
      rw [h2,certSyntax_exact,decodeCert_complete]
      rfl
    simp [payloadSyntax,ha,hm,hb,hc]

theorem payloadSyntax_exact (r m:Nat)(F w:Word):
    payloadSyntax (input r m F w)=(decodePayload w).isSome:=by
  apply Bool.eq_iff_iff.mpr
  rw [payloadSyntax_some,(fields_exact r m F w).2.2.2]
  exact Option.isSome_iff_exists.symm

#print axioms list_five
#print axioms payloadSyntax_some
#print axioms payloadSyntax_exact
end ATG.PaperII.PCMDynamicPayloadSyntax
