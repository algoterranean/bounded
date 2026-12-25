import PaperIIPCMEventDiscovery
import PaperIIPCMEventFrontExact
import PaperIIPCMEventRoundTrip
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMConflictCandidate
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHeadStep PCMRecordCompose
open PCMRecordTapeStep PCMLiteralLearner PCMFiniteLog PCMEventFrontCore PCMEventFrontExact PCMEventDiscovery ConePack

def verifyConflictWord (w:Word):Bool:=
  match decodeConflict w with
  | some c=>verifyConflict c
  | none=>false

/-- Exact raw decoded conflict indices, irrespective of their bits.
The original event builder uses lengths only; no unary validation
is smuggled into its syntax. -/
theorem conflict_indices {p:Word} {c:ConflictData} (h:decodeConflict p=some c):
    (nth 0 p).length=c.r.length ∧ (nth 1 p).length=c.j.length ∧ (nth 2 p).length=c.m.length :=by
  obtain ⟨h0,h1,h2⟩:=PCMEventRoundTrip.conflict_indices_exact h
  simp [h0,h1,h2]

def eventConflictWord (w:Word):Word:=nth 0 (nth 2 w)
theorem eventConflictWord_rep:WRep eventConflictWord:=compose_nth_rep 0 2
def ofConflict (i:Nat) (w:Word):Word:=nth i (eventConflictWord w)
theorem ofConflict_rep (i:Nat):WRep (ofConflict i):=
  PCMWordCompFull.wordComp (nth i) eventConflictWord (nth_rep i) eventConflictWord_rep

def candidateCheck (r:Nat) (w:Word):Bool:=
    eventSyntax (nth 2 w) && verifyConflictWord (eventConflictWord w) &&
    lengthW (ofConflict 0) (fun _=>List.replicate r true) w &&
    lengthW (ofConflict 1) (nth 0) w &&
    lengthW (ofConflict 2) (nth 1) w

theorem candidateCheck_rep (r:Nat) (hv:BRep verifyConflictWord):BRep (candidateCheck r):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMConjunctionFull.conjunction _ _
          (PCMBooleanComp.boolComp _ _ eventSyntax_rep (nth_rep 2))
          (PCMBooleanComp.boolComp _ _ hv eventConflictWord_rep))
        (lengthW_rep _ _ (ofConflict_rep 0) (ProducerBasic.const_rep _)))
      (lengthW_rep _ _ (ofConflict_rep 1) (nth_rep 0)))
    (lengthW_rep _ _ (ofConflict_rep 2) (nth_rep 1))

theorem event_conflict_iff (w:Word) (r j m:Nat):
    Event.conflict r j m∈eventAt w ↔
      (∃ p c, decode w=some [p] ∧ decodeConflict p=some c ∧ verifyConflict c=true ∧
            c.r.length=r ∧ c.j.length=j ∧ c.m.length=m) ∨
      (∃ p n c t,decode w=some [p,n] ∧ decodeConflict p=some c ∧ PCMCheckerWord.decodeCert n=some t ∧
           verifyConflict c=true ∧ c.r.length=r ∧ c.j.length=j ∧ c.m.length=m) :=by
  unfold eventAt
  cases h:decode w with
  | none=>simp [h]
  | some ls=>
    cases ls with
    | nil=>simp [h]
    | cons p ls=>
      cases ls with
      | nil=>
        cases hc:decodeConflict p with
        | none=>simp [h,hc]
        | some c=>
          by_cases hv:verifyConflict c=true
          · simp [hc,hv]
            exact ⟨fun ⟨a,b,c⟩=>⟨a.symm,b.symm,c.symm⟩,fun ⟨a,b,c⟩=>⟨a.symm,b.symm,c.symm⟩⟩
          · simp [hc,hv]
      | cons n ls=>
        cases ls with
        | nil=>
          cases hc:decodeConflict p <;> cases hn:PCMCheckerWord.decodeCert n <;> simp [hc,hn]
          rename_i c t
          by_cases hv:verifyConflict c=true
          · cases hnum:PCMNumericTrace.numericCert c.r.length c.j.length t <;> simp [hv,hnum]
            all_goals exact ⟨fun ⟨a,b,c⟩=>⟨a.symm,b.symm,c.symm⟩,fun ⟨a,b,c⟩=>⟨a.symm,b.symm,c.symm⟩⟩
          · simp [hv]
        | cons a ls=>simp [h]

theorem candidateCheck_exact (r:Nat)(w:Word):candidateCheck r w=conflictCandidate r w:=by
  apply Bool.eq_iff_iff.mpr
  unfold candidateCheck conflictCandidate
  rw [decide_eq_true_eq,event_conflict_iff]
  simp only [Bool.and_eq_true, eventSyntax_exact,lengthW_exact]
  constructor
  · rintro ⟨⟨⟨⟨hs,hv⟩,hr⟩,hj⟩,hm⟩
    rcases hs with ⟨p,he,hp⟩|⟨p,n,he,hp,hn⟩
    · obtain ⟨c,hc⟩:=Option.isSome_iff_exists.mp hp
      have hp0:nth 0 (nth 2 w)=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      obtain ⟨h0,h1,h2⟩:=conflict_indices hc
      exact Or.inl ⟨p,c,he,hc,by simpa [verifyConflictWord,eventConflictWord,hp0,hc] using hv,
        by simpa [ofConflict,eventConflictWord,hp0,h0] using hr,
        by simpa [ofConflict,eventConflictWord,hp0,h1] using hj,
        by simpa [ofConflict,eventConflictWord,hp0,h2] using hm⟩
    · obtain ⟨c,hc⟩:=Option.isSome_iff_exists.mp hp
      obtain ⟨t,ht⟩:=Option.isSome_iff_exists.mp hn
      have hp0:nth 0 (nth 2 w)=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      obtain ⟨h0,h1,h2⟩:=conflict_indices hc
      exact Or.inr ⟨p,n,c,t,he,hc,ht,by simpa [verifyConflictWord,eventConflictWord,hp0,hc] using hv,
        by simpa [ofConflict,eventConflictWord,hp0,h0] using hr,
        by simpa [ofConflict,eventConflictWord,hp0,h1] using hj,
        by simpa [ofConflict,eventConflictWord,hp0,h2] using hm⟩
  · rintro (⟨p,c,he,hc,hv,hr,hj,hm⟩|⟨p,n,c,t,he,hc,ht,hv,hr,hj,hm⟩)
    · have hp0:nth 0 (nth 2 w)=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      obtain ⟨h0,h1,h2⟩:=conflict_indices hc
      exact ⟨⟨⟨⟨Or.inl ⟨p,he,by simp [hc]⟩,by simp [verifyConflictWord,eventConflictWord,hp0,hc,hv]⟩,
         by simpa [ofConflict,eventConflictWord,hp0,h0] using hr⟩,
         by simpa [ofConflict,eventConflictWord,hp0,h1] using hj⟩,
         by simpa [ofConflict,eventConflictWord,hp0,h2] using hm⟩
    · have hp0:nth 0 (nth 2 w)=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      obtain ⟨h0,h1,h2⟩:=conflict_indices hc
      exact ⟨⟨⟨⟨Or.inr ⟨p,n,he,by simp [hc],by simp [ht]⟩,by simp [verifyConflictWord,eventConflictWord,hp0,hc,hv]⟩,
        by simpa [ofConflict,eventConflictWord,hp0,h0] using hr⟩,
        by simpa [ofConflict,eventConflictWord,hp0,h1] using hj⟩,
        by simpa [ofConflict,eventConflictWord,hp0,h2] using hm⟩

theorem conflictCandidate_rep (r:Nat) (hv:BRep verifyConflictWord):BRep (conflictCandidate r):=by
  have h:=candidateCheck_rep r hv
  rwa [funext (candidateCheck_exact r)] at h
#print axioms conflict_indices
#print axioms candidateCheck_rep
#print axioms event_conflict_iff
#print axioms candidateCheck_exact
#print axioms conflictCandidate_rep
end ATG.PaperII.PCMConflictCandidate
