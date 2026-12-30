import PlusComplete2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669 ATG.PAResearch.L2677 ATG.PAResearch.L2701
open Arithmetic (feval)
set_option maxHeartbeats 2000000

theorem codeStepPlus_exact (xs:List DFormula) (l:Line):
    codeStepPlus (xs.map gnumDF) l=(checkLinePlus xs l).map gnumDF:=by
  simp [codeStepPlus,decodePrev_exact]
  cases checkLinePlus xs l <;> rfl

theorem runNumericPlus_exact (prev:List DFormula) (ls:List Line):
    runNumericPlus (some (prev.map gnumDF)) ls=(runLinesPlus prev ls).map (List.map gnumDF):=by
  induction ls generalizing prev with
  | nil=>rfl
  | cons l ls ih=>
    simp only [runNumericPlus,List.foldl_cons]
    unfold numericAdvancePlus
    change List.foldl numericAdvancePlus ((codeStepPlus (prev.map gnumDF) l).map (fun r=>r::prev.map gnumDF)) ls = _
    rw [codeStepPlus_exact]
    cases he:checkLinePlus prev l with
    | none=>
      simp [runLinesPlus,he]
      have hn (l:List Line):List.foldl numericAdvancePlus none l=none:=by
        induction l with
        | nil=>rfl
        | cons a as ih=>simpa [numericAdvancePlus] using ih
      exact hn ls
    | some f=>
      simp only [Option.map_some,runLinesPlus,he]
      exact ih (f::prev)

theorem checkNumericPlus_exact (ls:List Line) (c:Nat):checkNumericPlus ls c=checkProofPlus ls c:=by
  unfold checkNumericPlus checkProofPlus
  rw [show (some ([]:List Nat))=some (([]:List DFormula).map gnumDF) from rfl,runNumericPlus_exact]
  cases h:runLinesPlus [] ls with
  | none=>rfl
  | some xs=>cases xs <;> rfl

theorem numericProofPlus_iff (f:DFormula): (∃ p:Nat,numericProofPlus p (gnumDF f)=true)↔Nonempty (PAProofPlus f):=by
  constructor
  · rintro ⟨p,hp⟩
    unfold numericProofPlus at hp
    split at hp
    · contradiction
    · rename_i ls hls
      rw [checkNumericPlus_exact] at hp
      exact checkProofPlus_sound hp
  · rintro ⟨p⟩
    obtain ⟨ls,hl⟩:=(checkProofPlus_iff f).mpr ⟨p⟩
    exact ⟨Encodable.encode ls,by simp [numericProofPlus,checkNumericPlus_exact,hl]⟩

theorem numericProofPlus_sound (A:Arithmetic) (P:ModelsPA A) (f:DFormula) (p:Nat)
    (hp:numericProofPlus p (gnumDF f)=true) (ρ:A.Env):feval A ρ f:=by
  obtain ⟨d⟩:=(numericProofPlus_iff f).mp ⟨p,hp⟩
  exact paProofPlus_sound A P d ρ

#print axioms codeStepPlus_exact
#print axioms runNumericPlus_exact
#print axioms checkNumericPlus_exact
#print axioms numericProofPlus_iff
#print axioms numericProofPlus_sound
end ATG.PAResearch.L2709
