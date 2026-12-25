import PaperIIPCMCertSyntaxExact
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMEventFrontExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMEnum ConePack PCMEventFrontCore
theorem conflictSyntax_exact (w:Word):
    conflictSyntax w=true ↔ (PCMLiteralLearner.decodeConflict w).isSome=true := by
  unfold conflictSyntax
  cases he:decode w with
  | none=>
    have h:arity 8 w=false:=Bool.eq_false_iff.mpr (fun h=>by
      obtain ⟨ls,_,hh⟩:=(arity_decode _ _).mp h
      rw [he] at hh
      contradiction)
    simp [h,PCMLiteralLearner.decodeConflict,he,Bind.bind,Option.bind]
  | some ls=>
    by_cases hl:ls.length=8
    · have ha:arity 8 w=true:=(arity_decode _ _).mpr ⟨_,hl,he⟩
      obtain ⟨a,b,c,d,e,f,g,h,rfl⟩:∃ a b c d e f g h:Word,ls=[a,b,c,d,e,f,g,h]:=by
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
                cases ls with
                | nil=>simp at hl
                | cons e ls=>
                  cases ls with
                  | nil=>simp at hl
                  | cons f ls=>
                    cases ls with
                    | nil=>simp at hl
                    | cons g ls=>
                      cases ls with
                      | nil=>simp at hl
                      | cons h ls=>
                        have hn:ls=[]:=by simpa using hl
                        exact ⟨a,b,c,d,e,f,g,h,by rw [hn]⟩
      have h5:nth 5 w=f:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      have h6:nth 6 w=g:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      have h7:nth 7 w=h:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      simp only [ha,true_and,Bool.and_eq_true,certSyntax_exact,h5,h6,h7,PCMLiteralLearner.decodeConflict,he,Bind.bind,Option.bind]
      cases hf:PCMCheckerWord.decodeCert f <;> cases hg:PCMCheckerWord.decodeCert g <;> cases hh:PCMCheckerWord.decodeCert h <;> simp [hf,hg,hh]
    · have ha:arity 8 w=false:=Bool.eq_false_iff.mpr (fun h=>by
        obtain ⟨l,hh,he'⟩:=(arity_decode _ _).mp h
        rw [he] at he'
        exact hl ((Option.some.inj he') ▸ hh))
      have hnone:PCMLiteralLearner.decodeConflict w=none:=by
        unfold PCMLiteralLearner.decodeConflict
        rw [he]
        simp only [Bind.bind,Option.bind]
        cases ls with
        | nil=>rfl
        | cons a0 ls=>
          cases ls with
          | nil=>rfl
          | cons a1 ls=>
            cases ls with
            | nil=>rfl
            | cons a2 ls=>
              cases ls with
              | nil=>rfl
              | cons a3 ls=>
                cases ls with
                | nil=>rfl
                | cons a4 ls=>
                  cases ls with
                  | nil=>rfl
                  | cons a5 ls=>
                    cases ls with
                    | nil=>rfl
                    | cons a6 ls=>
                      cases ls with
                      | nil=>rfl
                      | cons a7 ls=>
                        cases ls with
                        | nil=>exact False.elim (hl rfl)
                        | cons a ls=>rfl
      simp [ha,hnone]

theorem eventSyntax_exact (w:Word):
    eventSyntax w=true ↔
      (∃ p,decode w=some [p] ∧ (PCMLiteralLearner.decodeConflict p).isSome=true) ∨
      (∃ p n,decode w=some [p,n] ∧ (PCMLiteralLearner.decodeConflict p).isSome=true ∧
        (PCMCheckerWord.decodeCert n).isSome=true) := by
  unfold eventSyntax
  rw [Bool.and_eq_true,conflictSyntax_exact,Bool.or_eq_true,Bool.and_eq_true,certSyntax_exact]
  constructor
  · rintro ⟨hp,ha|⟨ha,hn⟩⟩
    · obtain ⟨ls,hl,he⟩:=(arity_decode _ _).mp ha
      have h:ls=[ls[0]]:=by
        apply List.ext_getElem
        · simp [hl]
        · intro i hi h' 
          have : i=0:=by omega
          subst i; rfl
      have hx:nth 0 w=ls[0]:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by omega)
      exact Or.inl ⟨_,he.trans (congrArg some h),by simpa [hx] using hp⟩
    · obtain ⟨ls,hl,he⟩:=(arity_decode _ _).mp ha
      have h:ls=[ls[0],ls[1]]:=by
        apply List.ext_getElem
        · simp [hl]
        · intro i hi h'
          have : i=0∨i=1:=by omega
          rcases this with rfl|rfl <;> rfl
      have hx:nth 0 w=ls[0]:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by omega)
      have hy:nth 1 w=ls[1]:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by omega)
      exact Or.inr ⟨_,_,he.trans (congrArg some h),by simpa [hx] using hp,by simpa [hy] using hn⟩
  · rintro (⟨p,he,hp⟩|⟨p,n,he,hp,hn⟩)
    · have hx:nth 0 w=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      exact ⟨by simpa [hx] using hp,Or.inl ((arity_decode _ _).mpr ⟨_,rfl,he⟩)⟩
    · have hx:nth 0 w=p:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      have hy:nth 1 w=n:=by rw [←decode_sound _ _ he];exact nth_encode _ _ (by simp)
      exact ⟨by simpa [hx] using hp,Or.inr ⟨(arity_decode _ _).mpr ⟨_,rfl,he⟩,by simpa [hy] using hn⟩⟩


#print axioms conflictSyntax_exact
#print axioms eventSyntax_exact
end ATG.PaperII.PCMEventFrontExact
