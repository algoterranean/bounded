import PaperIVPhysicalWordMany1091
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090

theorem w_right_zeros8 (L R : List Symbol) (j : Nat) :
    steps wordMachine (wRight 8 L (List.replicate j .zero++R)) j=
      wRight 8 (List.replicate j .zero++L) R := by
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,show j+1=1+j by omega,
      steps_add wordMachine _ 1 j]
    change steps wordMachine (step wordMachine (wRight 8 L (.zero::(List.replicate j .zero++R)))) j=_
    rw [w_stepR 8 8 .zero .zero _ _ rfl,ih]
    congr 1
    exact zeros_comm j L

/-- After all unary tally cells have been consumed, the original
ten-state word machine makes its terminal sweep and accepts on the
same physical cursor, preserving both sides of the tape exactly. -/
theorem word_terminal (L : List Symbol) (j : Nat) (taken rest : List Bool) :
    steps wordMachine (wordCursor L 0 j taken rest) (2*taken.length+2*j+5)=
      ⟨.halted .accept,(wordCursor L 0 j taken rest).tape⟩ := by
  let left := List.replicate j Symbol.zero++Symbol.mark::L
  let right := Symbol.mark::rest.map bitToSymbol
  have hstart : wordCursor L 0 j taken rest=
      wLeft 0 (.mark::(taken.reverse.map bitToSymbol++ .mark::left)) (rest.map bitToSymbol) := by
    simp [wordCursor,wLeft,backTape,left,List.append_assoc]; rfl
  have h1 : steps wordMachine (wordCursor L 0 j taken rest) 1=
      wLeft 1 (taken.reverse.map bitToSymbol++ .mark::left) right := by
    rw [hstart]; exact w_stepL 0 1 .mark .mark _ _ rfl
  have h2 := w_left_bits 1 (.mark::left) right taken.reverse (by intro b; cases b <;> rfl)
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse] at h2
  rw [←List.map_reverse] at h2
  have h3 := w_stepL 1 2 .mark .mark left (taken.map bitToSymbol++right) rfl
  have h4 := w_left_zeros (.mark::L) (.mark::(taken.map bitToSymbol++right)) j
  have h5 := w_turnR 2 8 .mark .mark L (List.replicate j .zero++ .mark::(taken.map bitToSymbol++right)) rfl
  have h6 := w_right_zeros8 (.mark::L) (.mark::(taken.map bitToSymbol++right)) j
  have h7 := w_stepR 8 9 .mark .mark (List.replicate j Symbol.zero++Symbol.mark::L) (taken.map bitToSymbol++right) rfl
  have h8 := w_right_bits 9 (.mark::left) right taken (by intro b; cases b <;> rfl)
  rw [←List.map_reverse] at h8
  rw [show 2*taken.length+2*j+5=(1+taken.length+1+j+1+j+1+taken.length)+1 by omega,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1+taken.length) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1) taken.length,
    steps_add wordMachine _ (1+taken.length+1+j+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1) j,
    steps_add wordMachine _ (1+taken.length+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1) j,
    steps_add wordMachine _ (1+taken.length) 1,
    steps_add wordMachine _ 1 taken.length,h1,h2]
  simp only [steps_succ,steps_zero]
  rw [h3,h4,h5,h6,h7,h8]
  simp [wordCursor,left,right,wRight,tapeAt,List.append_assoc]
  rfl

/-- Complete actual native accepting prefix-extraction pass, exact
tape and polynomial transition budget. -/
theorem native_take_halt (L : List Symbol) (part rest : List Bool) :
    steps wordMachine (wordCursor L part.length 0 [] (part++rest))
      (debitTicks 0 0 part.length+4*part.length+5)=
      ⟨.halted .accept,(wordCursor L 0 part.length part rest).tape⟩ ∧
      debitTicks 0 0 part.length+4*part.length+5≤(part.length+1)*(4*part.length+8) := by
  obtain ⟨he,hb⟩ := native_take_prefix L part rest
  constructor
  · rw [show debitTicks 0 0 part.length+4*part.length+5=
        debitTicks 0 0 part.length+(2*part.length+2*part.length+5) by omega,
      steps_add,he,word_terminal]
  · nlinarith

#print axioms w_right_zeros8
#print axioms word_terminal
#print axioms native_take_halt
end ATG.PaperIVPhysical1091
