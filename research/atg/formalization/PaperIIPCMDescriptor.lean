import PaperIIPCMConditionalWord
import PaperIIPCMOrdinalTable
import PaperIIPCMRecordCompose
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMDescriptor
open PaperI.Native PCMKernelClosure PCMRecordFields PCMEnum ConePack
open PCMConditionalWord PCMRecordCompose

/-- Routine decoding checks actual arity before preservation; invalid
descriptors get the literal marked encoding of the original default. -/
def routineRecord (w:Word):Word :=
  if arity 2 w then w else encodeRoutine defaultRoutine

theorem routineRecord_rep : WRep routineRecord :=
  ifWord_rep (arity 2) id (fun _=>encodeRoutine defaultRoutine)
    (arity_rep 2) PCMIdentity.identity_rep (ProducerBasic.const_rep _)

theorem routineRecord_exact (w:Word):
    routineRecord w=encodeRoutine ((decodeRoutine w).getD defaultRoutine) := by
  by_cases h:arity 2 w=true
  · obtain ⟨ls,hl,hd⟩:=(arity_decode _ _).mp h
    obtain ⟨a,b,rfl⟩:∃ a b:Word,ls=[a,b]:=by
      cases ls with
      | nil=>simp at hl
      | cons a ls=>
        cases ls with
        | nil=>simp at hl
        | cons b ls=>
          have hnil:ls=[]:=by simpa using hl
          exact ⟨a,b,by rw [hnil]⟩
    simp [routineRecord,h,decodeRoutine,hd,Bind.bind,Option.bind,encodeRoutine]
    exact (decode_sound _ _ hd).symm
  · have hd:decodeRoutine w=none:=by
      unfold decodeRoutine
      cases e:decode w with
      | none=>rfl
      | some ls=>
        cases ls with
        | nil=>rfl
        | cons a ls=>
          cases ls with
          | nil=>rfl
          | cons b ls=>
            cases ls with
            | nil=>exact False.elim (h ((arity_decode _ _).mpr ⟨_,rfl,e⟩))
            | cons c ls=>rfl
    simp [routineRecord,h,hd]

def routineOf (w:Word):Word:=routineRecord (wordAt w.length)
theorem routineOf_rep : WRep routineOf :=
  PCMWordCompFull.wordComp routineRecord (fun w=>wordAt w.length) routineRecord_rep PCMOrdinalFull.wordAt_rep
theorem routineOf_exact (w:Word):routineOf w=encodeRoutine (routineAt w.length):=
  routineRecord_exact _

def specValid (w:Word):Bool := arity 3 w && arity 2 (nth 0 w) && arity 2 (nth 1 w)

theorem specValid_rep : BRep specValid :=
  PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (arity_rep 3)
    (PCMBooleanComp.boolComp _ _ (arity_rep 2) (nth_rep 0)))
    (PCMBooleanComp.boolComp _ _ (arity_rep 2) (nth_rep 1))

def specRecord (w:Word):Word := if specValid w then w else
  encode [encodeRoutine defaultRoutine,encodeRoutine defaultRoutine,[]]

theorem specRecord_rep : WRep specRecord :=
  ifWord_rep specValid id (fun _=>encode [encodeRoutine defaultRoutine,encodeRoutine defaultRoutine,[]])
    specValid_rep PCMIdentity.identity_rep (ProducerBasic.const_rep _)

theorem routine_arity (w:Word): arity 2 w=true ↔ (decodeRoutine w).isSome=true := by
  constructor
  · intro h
    obtain ⟨ls,hl,hd⟩:=(arity_decode _ _).mp h
    cases ls with
    | nil=>simp at hl
    | cons a ls=>
      cases ls with
      | nil=>simp at hl
      | cons b ls=>
        have e:ls=[]:=by simpa using hl
        simp [decodeRoutine,hd,e,Bind.bind,Option.bind]
  · intro h
    unfold decodeRoutine at h
    cases e:decode w with
    | none=>simp [e,Bind.bind,Option.bind] at h
    | some ls=>
      cases ls with
      | nil=>simp [e,Bind.bind,Option.bind] at h
      | cons a ls=>
        cases ls with
        | nil=>simp [e,Bind.bind,Option.bind] at h
        | cons b ls=>
          cases ls with
          | nil=>exact (arity_decode _ _).mpr ⟨_,rfl,e⟩
          | cons c ls=>simp [e,Bind.bind,Option.bind] at h

theorem routine_reencode {w:Word} {r:Routine} (h:decodeRoutine w=some r):encodeRoutine r=w := by
  have hh:arity 2 w=true:=(routine_arity _).mpr (by simp [h])
  have e:=routineRecord_exact w
  simpa [routineRecord,hh,h] using e.symm

theorem specRecord_exact (w:Word):
    let p:=(decodeSpec w).getD (defaultRoutine,defaultRoutine,[])
    specRecord w=encode [encodeRoutine p.1,encodeRoutine p.2.1,p.2.2] := by
  cases hd:decode w with
  | none=>
    have ha:arity 3 w=false:=by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨ls,_,hs⟩:=(arity_decode _ _).mp h
      rw [hd] at hs
      contradiction
    simp [ha,specRecord,specValid,decodeSpec,hd,Bind.bind,Option.bind]
  | some ls=>
    have ha:arity 3 w=true ↔ ls.length=3:=by
      rw [arity_decode]
      constructor
      · rintro ⟨l,hl,he⟩
        rw [hd] at he
        exact (Option.some.inj he).symm ▸ hl
      · intro h
        exact ⟨ls,h,hd⟩
    by_cases hlen:ls.length=3
    · obtain ⟨a,b,c,rfl⟩:∃ a b c:Word,ls=[a,b,c]:=by
        cases ls with
        | nil=>simp at hlen
        | cons a ls=>
          cases ls with
          | nil=>simp at hlen
          | cons b ls=>
            cases ls with
            | nil=>simp at hlen
            | cons c ls=>
              have e:ls=[]:=by simpa using hlen
              exact ⟨a,b,c,by rw [e]⟩
      have henc:=decode_sound _ _ hd
      have h0:nth 0 w=a:=by rw [←henc];exact nth_encode _ _ (by simp)
      have h1:nth 1 w=b:=by rw [←henc];exact nth_encode _ _ (by simp)
      cases hs:decodeRoutine a <;> cases hq:decodeRoutine b
      all_goals simp [specRecord,specValid,ha.mpr hlen,h0,h1,routine_arity,hs,hq,decodeSpec,hd,Bind.bind,Option.bind]
      rename_i S Q
      rw [routine_reencode hs,routine_reencode hq,henc]
    · have hbad:arity 3 w=false:=Bool.eq_false_iff.mpr (fun h=>hlen (ha.mp h))
      simp [specRecord,specValid,hbad]
      have he:decodeSpec w=none:=by
        unfold decodeSpec
        rw [hd]
        cases ls with
        | nil=>rfl
        | cons a ls=>
          cases ls with
          | nil=>rfl
          | cons b ls=>
            cases ls with
            | nil=>rfl
            | cons c ls=>
              cases ls with
              | nil=>exact False.elim (hlen rfl)
              | cons d ls=>rfl
      simp [he]

def specOf (w:Word):Word:=specRecord (wordAt w.length)
theorem specOf_rep : WRep specOf :=
  PCMWordCompFull.wordComp specRecord (fun w=>wordAt w.length) specRecord_rep PCMOrdinalFull.wordAt_rep
theorem specOf_exact (w:Word):
    specOf w=encode [encodeRoutine (specAt w.length).1,encodeRoutine (specAt w.length).2.1,(specAt w.length).2.2]:=
  specRecord_exact _

#print axioms routineRecord_rep
#print axioms routineRecord_exact
#print axioms routineOf_rep
#print axioms routineOf_exact
#print axioms specValid_rep
#print axioms specRecord_rep
#print axioms routine_arity
#print axioms routine_reencode
#print axioms specRecord_exact
#print axioms specOf_rep
#print axioms specOf_exact
end ATG.PaperII.PCMDescriptor
