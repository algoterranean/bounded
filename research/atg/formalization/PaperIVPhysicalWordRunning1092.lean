import PaperIVPhysicalMultiwordLast1092
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090
theorem word_terminal_pre (L : List Symbol) (j : Nat) (taken rest : List Bool) :
    steps wordMachine (wordCursor L 0 j taken rest) (2*taken.length+2*j+4)=
      wRight 9 (taken.reverse.map bitToSymbol++ .mark::(List.replicate j .zero++ .mark::L)) (.mark::rest.map bitToSymbol) := by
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
  rw [show 2*taken.length+2*j+4=1+taken.length+1+j+1+j+1+taken.length by omega,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1) taken.length,
    steps_add wordMachine _ (1+taken.length+1+j+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1) j,
    steps_add wordMachine _ (1+taken.length+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1) j,
    steps_add wordMachine _ (1+taken.length) 1,
    steps_add wordMachine _ 1 taken.length,h1,h2]
  simp only [steps_succ,steps_zero]
  rw [h3,h4,h5,h6,h7,h8]


def takeTicks (t k : Nat) := debitTicks t 0 k+2*(t+k)+2*k+5

theorem word_general_take (L : List Symbol) (taken part rest : List Bool) :
    steps wordMachine (wordCursor L part.length 0 taken (part++rest))
      (takeTicks taken.length part.length)=
      ⟨.halted .accept,(wordCursor L 0 part.length (taken++part) rest).tape⟩ := by
  have h := word_debit_many L 0 0 taken part rest
  simp only [Nat.zero_add] at h
  unfold takeTicks
  rw [show debitTicks taken.length 0 part.length+2*(taken.length+part.length)+2*part.length+5=
      debitTicks taken.length 0 part.length+(2*(taken++part).length+2*part.length+5) by simp; omega,
    steps_add,h,word_terminal]

theorem word_general_running (L : List Symbol) (taken part rest : List Bool) (i : Nat)
    (hi:i<takeTicks taken.length part.length) :
    ∃ q,(steps wordMachine (wordCursor L part.length 0 taken (part++rest)) i).state=.running q := by
  apply running_prefix_before _ _ (takeTicks taken.length part.length-1) _ (by omega)
  have h := word_debit_many L 0 0 taken part rest
  simp only [Nat.zero_add] at h
  unfold takeTicks
  rw [show debitTicks taken.length 0 part.length+2*(taken.length+part.length)+2*part.length+5-1=
      debitTicks taken.length 0 part.length+(2*(taken++part).length+2*part.length+4) by simp; omega,
    steps_add,h,word_terminal_pre]
  exact ⟨9,rfl⟩

#print axioms word_terminal_pre
#print axioms word_general_take
#print axioms word_general_running
end ATG.PaperIVPhysical1091
