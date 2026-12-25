import PaperIVPhysicalMultiwordTrailingMany1092
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090

theorem word_short_pre (L : List Symbol) (n j : Nat) (taken : List Bool) :
    (steps wordMachine (wordCursor L (n+1) j taken [])
      (2*taken.length+2*j+5)).state=.running 5 := by
  let tail := List.replicate n Symbol.one++Symbol.mark::L
  let left := List.replicate j Symbol.zero++Symbol.one::tail
  let right := [Symbol.mark]
  have hstart : wordCursor L (n+1) j taken [] =
      wLeft 0 (.mark::(taken.reverse.map bitToSymbol++ .mark::left)) [] := by
    simp [wordCursor,wLeft,backTape,left,tail,List.replicate_succ,List.append_assoc]; rfl
  have h1 : steps wordMachine (wordCursor L (n+1) j taken []) 1 =
      wLeft 1 (taken.reverse.map bitToSymbol++ .mark::left) right := by
    rw [hstart]; exact w_stepL 0 1 .mark .mark _ _ rfl
  have h2 := w_left_bits 1 (.mark::left) right taken.reverse (by intro b; cases b <;> rfl)
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse] at h2
  rw [← List.map_reverse] at h2
  have h3 := w_stepL 1 2 .mark .mark left (taken.map bitToSymbol++right) rfl
  have h4 := w_left_zeros (Symbol.one::tail) (.mark::(taken.map bitToSymbol++right)) j
  have h5 := w_turnR 2 3 .one .zero tail (List.replicate j .zero++ .mark::(taken.map bitToSymbol++right)) rfl
  have h6 := w_right_zeros3 (Symbol.zero::tail) (.mark::(taken.map bitToSymbol++right)) j
  have h7 := w_stepR 3 4 .mark .mark (List.replicate j Symbol.zero++Symbol.zero::tail) (taken.map bitToSymbol++right) rfl
  have h8 := w_right_bits 4 (.mark::(List.replicate j Symbol.zero++Symbol.zero::tail)) right taken (by intro b; cases b <;> rfl)
  rw [←List.map_reverse] at h8
  have h9 := w_stepR 4 5 .mark .mark (taken.reverse.map bitToSymbol++ .mark::(List.replicate j Symbol.zero++Symbol.zero::tail)) [] rfl
  rw [show 2*taken.length+2*j+5=1+taken.length+1+j+1+j+1+taken.length+1 by omega,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1+taken.length) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1) taken.length,
    steps_add wordMachine _ (1+taken.length+1+j+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1) j,
    steps_add wordMachine _ (1+taken.length+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1) j,
    steps_add wordMachine _ (1+taken.length) 1,
    steps_add wordMachine _ 1 taken.length,h1,h2]
  simp only [steps_succ,steps_zero]
  rw [h3,h4,h5,h6,h7,h8,h9]
  rfl


def shortTicks (t z : Nat) := debitTicks t 0 z+2*(t+z)+2*z+6

theorem shortTicks_positive (t z : Nat) : 0<shortTicks t z := by unfold shortTicks; omega

theorem word_general_short_pre (L : List Symbol) (k : Nat) (taken part : List Bool)
    (hk:part.length<k) :
    (steps wordMachine (wordCursor L k 0 taken part)
      (shortTicks taken.length part.length-1)).state=.running 5 := by
  obtain ⟨m,hm⟩ : ∃ m, k=m+1+part.length := ⟨k-part.length-1,by omega⟩
  rw [hm]
  have he := word_debit_many L (m+1) 0 taken part []
  simp only [List.append_nil,Nat.zero_add] at he
  unfold shortTicks
  rw [show debitTicks taken.length 0 part.length+2*(taken.length+part.length)+2*part.length+6-1=
      debitTicks taken.length 0 part.length+(2*(taken++part).length+2*part.length+5) by simp; omega,
    steps_add,he,word_short_pre]

theorem word_general_short (L : List Symbol) (k : Nat) (taken part : List Bool)
    (hk:part.length<k) :
    (steps wordMachine (wordCursor L k 0 taken part)
      (shortTicks taken.length part.length)).state=.halted .reject := by
  obtain ⟨m,hm⟩ : ∃ m, k=m+1+part.length := ⟨k-part.length-1,by omega⟩
  rw [hm]
  have he := word_debit_many L (m+1) 0 taken part []
  simp only [List.append_nil,Nat.zero_add] at he
  unfold shortTicks
  rw [show debitTicks taken.length 0 part.length+2*(taken.length+part.length)+2*part.length+6=
      debitTicks taken.length 0 part.length+(2*(taken++part).length+2*part.length+6) by simp; omega,
    steps_add,he,word_short_reject]

theorem word_general_short_running (L : List Symbol) (k : Nat) (taken part : List Bool)
    (hk:part.length<k) (i : Nat) (hi:i<shortTicks taken.length part.length) :
    ∃ q,(steps wordMachine (wordCursor L k 0 taken part) i).state=.running q := by
  apply running_prefix_before _ _ (shortTicks taken.length part.length-1) _ (by omega)
  exact ⟨5,word_general_short_pre L k taken part hk⟩

#print axioms word_short_pre
#print axioms word_general_short_pre
#print axioms word_general_short
#print axioms word_general_short_running
end ATG.PaperIVPhysical1091
