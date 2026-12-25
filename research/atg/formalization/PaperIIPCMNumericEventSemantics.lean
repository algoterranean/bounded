import PaperIIPCMEventAnswer
import PaperIIPCMEventRoundTrip
import PaperIIPCMEventFrontExact
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMNumericEventSemantics
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack
open PCMNativeCert PCMCheckerWord PCMLiteralLearner PCMEventRoundTrip PCMEventFrontCore
open PCMEventFrontExact PCMEventAnswer PCMFiniteLog PCMNumericTrace PCMEnum

def event2 (w:Word):Bool:=arity 2 w && eventSyntax w
theorem event2_rep:BRep event2:=
  PCMConjunctionFull.conjunction _ _ (arity_rep 2) eventSyntax_rep

theorem event2_exact (w:Word):event2 w=true ↔
    ∃ c:ConflictData,∃ t:Cert,w=encode [encodeConflict c,encodeCert t] :=by
  unfold event2
  rw [Bool.and_eq_true,eventSyntax_exact,arity_decode]
  constructor
  · rintro ⟨⟨ls,hl,he⟩,h⟩
    rcases h with ⟨p,hp,_⟩|⟨p,n,hp,hc,ht⟩
    · rw [hp] at he
      have hl':ls=[p]:=(Option.some.inj he).symm
      simp [hl'] at hl
    · obtain ⟨c,hc'⟩:=Option.isSome_iff_exists.mp hc
      obtain ⟨t,ht'⟩:=Option.isSome_iff_exists.mp ht
      exact ⟨c,t,by rw [decodeConflict_sound hc',decodeCert_sound ht',decode_sound _ _ hp]⟩
  · rintro ⟨c,t,rfl⟩
    exact ⟨⟨_,rfl,decode_complete _⟩,Or.inr ⟨_,_,decode_complete _,by simp [decodeConflict_complete],by simp [decodeCert_complete]⟩⟩

theorem event_numeric_iff (w:Word)(r j B:Nat):
    Event.numeric r j B ∈ eventAt w ↔
      ∃ c:ConflictData,∃ t:Cert,w=encode [encodeConflict c,encodeCert t] ∧
        verifyConflict c=true ∧ c.r.length=r ∧ c.j.length=j ∧ numericCert r j t=some B :=by
  constructor
  · intro h
    unfold eventAt at h
    cases hd:decode w with
    | none=>simp [hd] at h
    | some ws=>
      cases ws with
      | nil=>simp [hd] at h
      | cons p ws=>
        cases ws with
        | nil=>
          cases hc:decodeConflict p with
          | none=>simp [hd,hc] at h
          | some c=>by_cases hv:verifyConflict c=true <;> simp [hd,hc,hv] at h
        | cons n ws=>
          cases ws with
          | nil=>
            cases hc:decodeConflict p <;> cases ht:decodeCert n <;> simp [hd,hc,ht] at h
            rename_i c t
            by_cases hv:verifyConflict c=true
            · cases hn:numericCert c.r.length c.j.length t <;> simp [hv,hn] at h
              obtain ⟨hr,hj,hB⟩:=h
              refine ⟨c,t,?_,hv,hr.symm,hj.symm,?_⟩
              · rw [decodeConflict_sound hc,decodeCert_sound ht,decode_sound _ _ hd]
              · simpa [hr,hj,hB] using hn
            · simp [hv] at h
          | cons a ws=>simp [hd] at h
  · rintro ⟨c,t,rfl,hv,hr,hj,hB⟩
    simp [eventAt,decode_complete,decodeConflict_complete,decodeCert_complete,hv,hr,hj,hB]

theorem numericOption_iff (w:Word)(r j B:Nat):
    numericOption r j w=some B ↔
      ∃ c:ConflictData,∃ t:Cert,w=encode [encodeConflict c,encodeCert t] ∧
        verifyConflict c=true ∧ c.r.length=r ∧ c.j.length=j ∧ numericCert r j t=some B :=by
  rw [numeric_mem,event_numeric_iff]

theorem numericCert_marked_iff (r j:Nat)(t:Cert)(B:Nat):
    numericCert r j t=some B ↔
      ∃ raw:Word,firstAccept (numericCode r) (PCMBatch.unaryInput j) t=some (mark raw) ∧ wordCode raw=B :=by
  constructor
  · intro h
    unfold numericCert at h
    cases hw:firstAccept (numericCode r) (PCMBatch.unaryInput j) t with
    | none=>simp [hw] at h
    | some out=>
      cases hu:unmark out with
      | none=>simp [hw,hu,Bind.bind,Option.bind] at h
      | some raw=>
        simp [hw,hu,Bind.bind,Option.bind] at h
        exact ⟨raw,by rw [←unmark_exact hu],h⟩
  · rintro ⟨raw,hw,rfl⟩
    simp [numericCert,hw,unmark_mark,Bind.bind,Option.bind]

#print axioms event2_rep
#print axioms event2_exact
#print axioms event_numeric_iff
#print axioms numericOption_iff
#print axioms numericCert_marked_iff
end ATG.PaperII.PCMNumericEventSemantics
