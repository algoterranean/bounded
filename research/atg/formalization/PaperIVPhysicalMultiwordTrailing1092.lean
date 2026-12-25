import PaperIVPhysicalMultiwordBound1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

/-- For a complete current word, a composite body cannot reach its
start state on blank: in the word stage this would reject before the
proved word accept, and in reset stage the state is in the right
component (or halted). -/
theorem row_body_noexit (L : List Symbol) (n j : Nat) (taken part rest : List Bool)
    (i : Nat) :
    ¬ ((steps rowBody (rowStart L n j part.length taken (part++rest)) i).state=.running rowBody.start ∧
       (steps rowBody (rowStart L n j part.length taken (part++rest)) i).tape.read=.blank) := by
  intro ⟨hs,hb⟩
  let t := takeTicks taken.length part.length
  let c := wordCursor (countLeft L n j) part.length 0 taken (part++rest)
  by_cases hi:i<t
  · have hrun (v : Nat) (hv:v ≤ i) := word_general_running (countLeft L n j) taken part rest v (by omega)
    have he := steps_seq_left_match wordMachine rowReset c i hrun
    change steps rowBody (rowStart L n j part.length taken (part++rest)) i=_ at he
    rw [he] at hs hb
    cases hc:(steps wordMachine c i).state with
    | halted h =>
      rw [hc] at hs; cases hs
    | running q =>
      rw [hc] at hs
      have hq : q=wordMachine.start := by
        change (MachineState.running (liftFinLeft 12 q) : MachineState 22)=.running rowBody.start at hs
        have hf : liftFinLeft 12 q = rowBody.start := MachineState.running.inj hs
        apply Fin.ext
        exact congrArg (fun x : Fin 22=>x.val) hf
      have hbad : (steps wordMachine c (i+1)).state=.halted .reject := by
        rw [steps_succ]
        unfold step
        rw [hc,hq]
        change (steps wordMachine c i).tape.read=.blank at hb
        rw [hb]
        rfl
      have hh : steps wordMachine c t=steps wordMachine c (i+1) := by
        rw [show t=i+1+(t-(i+1)) by omega,steps_add,halted_frozen _ _ ⟨_,hbad⟩]
      have hgood := word_general_take (countLeft L n j) taken part rest
      change steps wordMachine c t=_ at hgood
      rw [hh] at hgood
      have hf := congrArg Config.state hgood
      rw [hbad] at hf
      cases hf
  · have hEq : i=t+(i-t) := by omega
    rw [hEq,row_body_eq] at hs
    cases hc:(steps rowReset (rrStart L n j part.length (taken++part) rest) (i-t)).state with
    | halted h => rw [hc] at hs; cases hs
    | running q =>
      rw [hc] at hs
      have hf : liftFinRight 10 q = rowBody.start := MachineState.running.inj hs
      have hv := congrArg Fin.val hf
      change 10+q.val=0 at hv
      omega

/-- Final-row trailing bits rejected by the actual looping machine,
not just its reset component. The loop never mistakes a blank during
this row for its exit marker; only the start state may exit. -/
theorem row_loop_last_trailing (L : List Symbol) (j : Nat) (taken part rest : List Bool)
    (hrest:rest≠[]) :
    ∃ s≤lastTicks taken.length part.length j,
      (steps rowLoop (rowStart L 1 j part.length taken (part++rest)) s).state=.halted .reject := by
  classical
  let c := rowStart L 1 j part.length taken (part++rest)
  let m := lastTicks taken.length part.length j
  have he := row_body_last L j taken part rest
  have hb : rest.isEmpty=false := by cases rest <;> simp_all
  rw [hb] at he
  simp only [Bool.false_eq_true,if_false] at he
  let H : ∃ t, (steps rowBody c t).state=.halted .reject := ⟨m,congrArg Config.state he⟩
  let t := Nat.find H
  have ht:t≤m := Nat.find_min' H (congrArg Config.state he)
  have ha:(steps rowBody c t).state=.halted .reject := Nat.find_spec H
  have hr (i:Nat) (hi:i<t) : ∃ q,(steps rowBody c i).state=.running q := by
    cases hc:(steps rowBody c i).state with
    | running q => exact ⟨q,rfl⟩
    | halted h =>
      have hx : steps rowBody c t=steps rowBody c i := by rw [show t=i+(t-i) by omega,steps_add,halted_frozen _ _ ⟨h,hc⟩]
      rw [hx,hc] at ha
      cases ha
      have hh:t ≤ i := Nat.find_min' H hc
      omega
  have hn (i:Nat) (hi:i<t) := row_body_noexit L 1 j taken part rest i
  have hall : ∀ i≤t, (steps rowLoop c i)=(steps rowBody c i) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt:i<t := by omega
      obtain ⟨q,hq⟩ := hr i hlt
      rw [steps_succ,steps_succ,ih (by omega)]
      have hex : ¬ (q=rowBody.start ∧ (steps rowBody c i).tape.read=.blank) := by
        intro ⟨h1,h2⟩
        exact hn i hlt ⟨by rw [hq,h1],h2⟩
      have hnon : (rowBody.transition q (steps rowBody c i).tape.read).nextState ≠ .halted .accept := by
        intro hh
        have hacc:(steps rowBody c (i+1)).state=.halted .accept := by
          rw [steps_succ]; unfold step; rw [hq]; exact hh
        have hz : steps rowBody c t=steps rowBody c (i+1) := by rw [show t=i+1+(t-(i+1)) by omega,steps_add,halted_frozen _ _ ⟨_,hacc⟩]
        rw [hz,hacc] at ha
        cases ha
      exact step_loop_with_exit_match rowBody .blank (steps rowBody c i) q hq hex hnon
  exact ⟨t,ht,by rw [hall t (by rfl)]; exact ha⟩

#print axioms row_body_noexit
#print axioms row_loop_last_trailing
end ATG.PaperIVPhysical1092
