import PaperIVPhysicalWordShort1093

namespace ATG.PaperIVPhysical1093
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091 ATG.PaperIVPhysical1092

theorem row_short_pre (L : List Symbol) (n j k : Nat) (taken part : List Bool)
    (hk:part.length<k) :
    (steps rowBody (rowStart L n j k taken part) (shortTicks taken.length part.length-1)).state=
      .running (liftFinLeft 12 (5 : Fin 10)) := by
  let c := wordCursor (countLeft L n j) k 0 taken part
  let t := shortTicks taken.length part.length-1
  have hrun (i : Nat) (hi:i≤t) := word_general_short_running (countLeft L n j) k taken part hk i (by
    have := shortTicks_positive taken.length part.length; omega)
  have he := steps_seq_left_match wordMachine rowReset c t hrun
  change steps rowBody (rowStart L n j k taken part) t=_ at he
  rw [he,word_general_short_pre _ _ _ _ hk]
  rfl

theorem row_short_reject (L : List Symbol) (n j k : Nat) (taken part : List Bool)
    (hk:part.length<k) :
    (steps rowBody (rowStart L n j k taken part) (shortTicks taken.length part.length)).state=
      .halted .reject := by
  let c := wordCursor (countLeft L n j) k 0 taken part
  let t := shortTicks taken.length part.length-1
  have hrun (i : Nat) (hi:i≤t) := word_general_short_running (countLeft L n j) k taken part hk i (by
    have := shortTicks_positive taken.length part.length; omega)
  have he := steps_seq_left_match wordMachine rowReset c t hrun
  change steps rowBody (rowStart L n j k taken part) t=_ at he
  have hpre := word_general_short_pre (countLeft L n j) k taken part hk
  have hbad := word_general_short (countLeft L n j) k taken part hk
  have ht : t+1=shortTicks taken.length part.length := by
    have := shortTicks_positive taken.length part.length; omega
  rw [←ht,steps_succ] at hbad ⊢
  change (step wordMachine (steps wordMachine c t)).state=_ at hbad
  unfold step at hbad
  rw [hpre] at hbad
  change (wordMachine.transition 5 (steps wordMachine c t).tape.read).nextState=.halted .reject at hbad
  rw [he,hpre]
  change (step (seq wordMachine rowReset) ⟨.running (liftFinLeft 12 (5 : Fin 10)),(steps wordMachine c t).tape⟩).state=_
  rw [step_seq_left]
  change (liftTransitionLeftRedirect 12 rowReset.start
    (wordMachine.transition 5 (steps wordMachine c t).tape.read)).nextState=.halted .reject
  unfold liftTransitionLeftRedirect
  rw [hbad]
  rfl

theorem row_loop_current_short (L : List Symbol) (n j k : Nat) (taken part : List Bool)
    (hk:part.length<k) :
    (steps rowLoop (rowStart L n j k taken part) (shortTicks taken.length part.length)).state=
      .halted .reject := by
  let c := rowStart L n j k taken part
  let t := shortTicks taken.length part.length-1
  have ht : t+1=shortTicks taken.length part.length := by
    have := shortTicks_positive taken.length part.length; omega
  have hp : (steps rowBody c t).state=.running (liftFinLeft 12 (5 : Fin 10)) :=
    row_short_pre L n j k taken part hk
  have hb : (steps rowBody c (t+1)).state=.halted .reject := by
    rw [ht]; exact row_short_reject L n j k taken part hk
  have hrun (i : Nat) (hi:i≤t) : ∃ q,(steps rowBody c i).state=.running q :=
    running_prefix_before _ _ t i hi ⟨_,hp⟩
  have hno (i : Nat) (hi:i≤t) :
      ¬ ((steps rowBody c i).state=.running rowBody.start ∧ (steps rowBody c i).tape.read=.blank) := by
    intro ⟨h1,h2⟩
    by_cases he:i=t
    · rw [he,hp] at h1
      have hf := MachineState.running.inj h1
      have hh := congrArg (fun q : Fin 22 => q.val) hf
      change 5=0 at hh
      omega
    · have hbad : (steps rowBody c (i+1)).state=.halted .reject := by
        rw [steps_succ]; exact body_blank_reject _ h1 h2
      have hx : steps rowBody c t=steps rowBody c (i+1) := by
        rw [show t=i+1+(t-(i+1)) by omega,steps_add,halted_frozen _ _ ⟨_,hbad⟩]
      rw [hx,hbad] at hp
      cases hp
  have hm := steps_loop_with_exit_match rowBody .blank c t hrun (fun i hi=>hno i (by omega))
  change steps rowLoop c t=_ at hm
  have hbad : (rowBody.transition (liftFinLeft 12 (5 : Fin 10)) (steps rowBody c t).tape.read).nextState=.halted .reject := by
    rw [steps_succ] at hb
    unfold step at hb
    rw [hp] at hb
    exact hb
  have hfinal : step rowLoop (steps rowBody c t)=step rowBody (steps rowBody c t) := by
    apply step_loop_with_exit_match rowBody .blank _ _ hp
    · intro ⟨h1,h2⟩
      exact hno t (by rfl) ⟨by rw [hp,h1],h2⟩
    · rw [hbad]
      intro h
      cases h
  change (steps rowLoop c (shortTicks taken.length part.length)).state=_
  rw [←ht,steps_succ,hm,hfinal]
  exact hb

#print axioms row_short_pre
#print axioms row_short_reject
#print axioms row_loop_current_short
end ATG.PaperIVPhysical1093
