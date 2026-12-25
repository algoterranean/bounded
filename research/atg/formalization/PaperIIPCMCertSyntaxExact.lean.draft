import PaperIIPCMEventFrontCore
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMEventFrontExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMEnum ConePack PCMEventFrontCore
theorem certSyntax_exact (w:Word):
    certSyntax w=true ↔ (PCMCheckerWord.decodeCert w).isSome=true := by
  unfold certSyntax
  cases he:decode w with
  | none=>
    have h:arity 4 w=false:=Bool.eq_false_iff.mpr (fun h=>by
      obtain ⟨ls,_,hh⟩:=(arity_decode _ _).mp h
      rw [he] at hh
      contradiction)
    simp [h,PCMCheckerWord.decodeCert,he,Bind.bind,Option.bind]
  | some ls=>
    by_cases hl:ls.length=4
    · obtain ⟨a,b,c,d,rfl⟩:∃ a b c d:Word, ls=[a,b,c,d]:=by
        cases ls with
        | nil=>simp at hl
        | cons a ls=>
          cases ls with
          | nil=>simp at hl
          | cons b ls=>
            cases ls with
            | nil=>simp at hl
            | cons c ls=>
              cases ls with
              | nil=>simp at hl
              | cons d ls=>
                have e:ls=[]:=by simpa using hl
                exact ⟨a,b,c,d,by rw [e]⟩
      have ha:arity 4 w=true:=(arity_decode _ _).mpr ⟨_,rfl,he⟩
      have h3:nth 3 w=d:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      cases e:decode d <;> simp [ha,h3,PCMCheckerWord.decodeCert,he,e,Bind.bind,Option.bind]
    · have ha:arity 4 w=false:=Bool.eq_false_iff.mpr (fun h=>by
        obtain ⟨l,hh,he'⟩:=(arity_decode _ _).mp h
        rw [he] at he'
        exact hl ((Option.some.inj he') ▸ hh))
      have hnone:PCMCheckerWord.decodeCert w=none:=by
        unfold PCMCheckerWord.decodeCert
        rw [he]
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
              | nil=>rfl
              | cons d ls=>
                cases ls with
                | nil=>exact False.elim (hl rfl)
                | cons e ls=>rfl
      simp [ha,hnone]


#print axioms certSyntax_exact
end ATG.PaperII.PCMEventFrontExact
