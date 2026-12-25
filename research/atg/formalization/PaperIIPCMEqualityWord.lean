import PaperIIPCMFiniteComposition
import PaperIIPCMEquality

/-! Actual previous equality kernel falls inside the clock-terminal
one-work source fragment. No equality primitive or assumed output
compiler: the new native search table emits the exact Boolean word. -/
namespace ATG.PaperII.PCMEqualityWord
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMEquality
open PCMBoolWord (drun frozen_drun source_state)
open PCMDecisionCounter

theorem terminal_result (F : Word) :
    let T := (F.length+2)^2
    (drun spec F T T).state = if eqPair F then spec.q else spec.q+1 := by
  intro T
  have hT : F.length<T := by dsimp [T]; rw [pow_two]; simp only [Nat.add_mul,Nat.mul_add]; omega
  have acheive : ∃ t, t≤T ∧ (drun spec F T t).state =
      if eqPair F then spec.q else spec.q+1 := by
    rw [eq_semantics]
    cases hh : RawParser.readUnaryHeader F with
    | none =>
      refine ⟨F.length+2,?_,?_⟩
      · dsimp [T]; rw [pow_two]; exact Nat.le_mul_self _
      · unfold drun
        rw [missing_run F T hh hT]
        rfl
    | some p =>
      obtain ⟨n,tail⟩ := p
      have hF : F=List.replicate n true ++ false::tail := by
        simpa [List.append_assoc] using (RawParser.readUnaryHeader_iff _ _ _).mp hh
      have hT' : (List.replicate n true ++ false::tail).length<T := by rw [←hF]; exact hT
      by_cases hn : n≤tail.length
      · obtain ⟨t,h,j,ht,hr⟩:=good_run n tail T hn hT'
        rw [←hF] at hr
        refine ⟨t,?_,?_⟩
        · have hlen : F.length=n+1+tail.length := by rw [hF]; simp; omega
          dsimp [T]; rw [pow_two]; simp only [Nat.add_mul,Nat.mul_add]; omega
        · unfold drun
          rw [hr]
          simp [cfg,spec,hn,beq_iff_eq]
      · have hr := truncated_run n tail T (by omega) hT'
        rw [←hF] at hr
        refine ⟨F.length+2,?_,?_⟩
        · dsimp [T]; rw [pow_two]; exact Nat.le_mul_self _
        · unfold drun
          rw [hr]
          simp [cfg,spec,hn]
  obtain ⟨t,ht,hr⟩:=acheive
  have ht' : spec.q≤(drun spec F T t).state := by rw [hr]; split <;> omega
  have he : drun spec F T T=drun spec F T (t+(T-t)) :=
    congrArg (fun u=>drun spec F T u) (by omega)
  rw [he,frozen_drun _ _ _ _ _ ht',hr]

theorem terminal (F : Word) :
    let T := (F.length+2)^2
    spec.q≤(drun spec F T T).state := by
  intro T
  rw [terminal_result]
  split <;> omega

theorem eq_word_rep : WRep (fun F => asBit (eqPair F)) := by
  have hb := PCMBoolWord.boolWord_rep spec 1 terminal
  obtain ⟨r,hr⟩:=hb
  refine ⟨r,fun F=>?_⟩
  rw [hr]
  change mark [decisionValue (routine spec 1) (mark F)] = mark [eqPair F]
  rw [source_state,terminal_result]
  cases eqPair F <;> simp [spec]

#print axioms terminal_result
#print axioms terminal
#print axioms eq_word_rep
end ATG.PaperII.PCMEqualityWord
