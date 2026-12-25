import PaperIVPhysicalWordRunning1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

def rowBody : TM 22 := seq wordMachine rowReset

def rowStart (L : List Symbol) (n j k : Nat) (taken rest : List Bool) : Config 22 :=
  ⟨.running rowBody.start,(wordCursor (countLeft L n j) k 0 taken rest).tape⟩

theorem takeTicks_positive (t k : Nat) : 0<takeTicks t k := by unfold takeTicks; omega

theorem row_body_eq (L : List Symbol) (n j : Nat) (taken part rest : List Bool) (s : Nat) :
    steps rowBody (rowStart L n j part.length taken (part++rest)) (takeTicks taken.length part.length+s)=
      ⟨liftStateRight 10 (steps rowReset (rrStart L n j part.length (taken++part) rest) s).state,
         (steps rowReset (rrStart L n j part.length (taken++part) rest) s).tape⟩ := by
  let c := wordCursor (countLeft L n j) part.length 0 taken (part++rest)
  let mid := (wordCursor (countLeft L n j) 0 part.length (taken++part) rest).tape
  let t := takeTicks taken.length part.length
  have ht : t-1+1=t := by have := takeTicks_positive taken.length part.length; omega
  have he : steps wordMachine c (t-1+1)=⟨.halted .accept,mid⟩ := by
    rw [ht]; exact word_general_take _ _ _ _
  have hrun (i : Nat) (hi:i≤t-1) := word_general_running (countLeft L n j) taken part rest i (by
    have := takeTicks_positive taken.length part.length; omega)
  have hmid : (steps wordMachine c (t-1+1)).tape=mid := by rw [he]
  have hacc : (steps wordMachine c (t-1+1)).state=.halted .accept := by rw [he]
  have hd := steps_seq_redirect_config wordMachine rowReset c mid (t-1) hrun
    hacc hmid
  rw [ht] at hd
  change steps rowBody (rowStart L n j part.length taken (part++rest)) t =_ at hd
  rw [steps_add,hd]
  exact steps_seq_right_match wordMachine rowReset (rrStart L n j part.length (taken++part) rest) s

def moreTicks (t k j : Nat) : Nat := takeTicks t k+2*(t+k)+2*k+2*j+9

def lastTicks (t k j : Nat) : Nat := takeTicks t k+2*(t+k)+2*k+2*j+10

theorem row_body_more (L : List Symbol) (n j : Nat) (taken part rest : List Bool) :
    steps rowBody (rowStart L (n+2) j part.length taken (part++rest))
      (moreTicks taken.length part.length j)=
      ⟨.halted .accept,(rowStart L (n+1) (j+1) part.length (taken++part) rest).tape⟩ := by
  unfold moreTicks
  rw [show takeTicks taken.length part.length+2*(taken.length+part.length)+2*part.length+2*j+9=
      takeTicks taken.length part.length+(2*(taken++part).length+2*part.length+2*j+9) by simp; omega,
    row_body_eq,rr_continue_full]
  rfl

theorem row_body_last (L : List Symbol) (j : Nat) (taken part rest : List Bool) :
    steps rowBody (rowStart L 1 j part.length taken (part++rest))
      (lastTicks taken.length part.length j)=
      ⟨.halted (if rest.isEmpty then .accept else .reject),
       lastTape L j part.length (taken++part) rest⟩ := by
  unfold lastTicks
  rw [show takeTicks taken.length part.length+2*(taken.length+part.length)+2*part.length+2*j+10=
      takeTicks taken.length part.length+(2*(taken++part).length+2*part.length+2*j+10) by simp; omega,
    row_body_eq,rr_last_full]
  rfl

#print axioms row_body_eq
#print axioms row_body_more
#print axioms row_body_last
end ATG.PaperIVPhysical1092
