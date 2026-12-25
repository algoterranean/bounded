import PaperIVTokenReadback1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091

def rawLoop (i : Nat) (w : List Bool) (out : List Token) : Config 23 :=
  atRight qLoop [] (.mark::(blanks i++bits w++.mark::.blank::symbols out))

def rawForwardClock (i n o : Nat) := 1+i+2+n+1+1+o+1
def rawBackClock (i n o : Nat) := o+1+1+(i+2+n)+1

theorem raw_bits_append (x y : List Bool) : bits (x++y)=bits x++bits y := by simp [bits]

theorem raw_decode_forward (i : Nat) (t : Token) (w : List Bool) (out : List Token) :
    steps decodeMachine (rawLoop i (tokenBits t++w) out) (rawForwardClock i w.length out.length) =
      atLeft qRetOut ((symbols out).reverse++
        .blank::.mark::((blanks (i+2)++bits w).reverse++[.mark])) [tokenSym t] := by
  unfold rawLoop rawForwardClock
  rw [raw_bits_append]
  simp only [List.append_assoc,steps_add,one_step]
  rw [step_right decodeMachine _ _ _ _ _ _ rfl,skip_blanks,read_token]
  have hs := seek_bits t (w) (.blank::.blank::(blanks i++[.mark]))
    (.mark::.blank::symbols out)
  rw [hs]
  rw [step_right decodeMachine (qSeek t) (qGap t) _ _ .mark .mark (by cases t <;> rfl)]
  rw [step_right decodeMachine _ _ _ _ _ _ (gap_tr t)]
  rw [output_scan]
  rw [blank_move_left _ _ _ _ (by rw [out_tr,writeOut,if_pos rfl])]
  have hb (j : Nat) (S : List Symbol) : .blank::(blanks j++S)=blanks j++ .blank::S := by
    induction j with
    | zero => rfl
    | succ j ih=>simp [blanks_succ,ih]
  simp [blanks_succ,blanks_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,hb]

theorem raw_decode_backward (i : Nat) (t : Token) (w : List Bool) (out : List Token) :
    steps decodeMachine
      (atLeft qRetOut ((symbols out).reverse++
        .blank::.mark::((blanks (i+2)++bits w).reverse++[.mark])) [tokenSym t])
      (rawBackClock i w.length out.length) =
      rawLoop (i+2) w (out++[t]) := by
  unfold rawBackClock
  rw [show out.length+1+1+(i+2+w.length)+1=
    out.length+(1+(1+((i+2+w.length)+1))) by omega]
  rw [steps_add,return_output_scan]
  rw [steps_add,one_step,step_left decodeMachine _ _ _ _ _ _ rfl]
  rw [steps_add,one_step,step_left decodeMachine _ _ _ _ _ _ rfl]
  have hr := return_raw_scan (i+2) (w) [.mark] (.mark::.blank::(symbols out++[tokenSym t]))
  rw [steps_add,hr,one_step]
  change step decodeMachine (atRight qRetRaw [] (.mark::(blanks (i+2)++bits w++
    .mark::.blank::(symbols out++[tokenSym t]))))=_
  rw [stay decodeMachine _ _ _ _ _ _ rfl]
  simp [rawLoop,symbols,List.append_assoc]

def rawRoundClock (i n o : Nat) := rawForwardClock i n o+rawBackClock i n o

theorem rawRoundClock_eq (i n o : Nat) :
    rawRoundClock i n o=2*i+2*n+2*o+11 := by
  unfold rawRoundClock rawForwardClock rawBackClock
  omega

theorem raw_decode_round (i : Nat) (t : Token) (w : List Bool) (out : List Token) :
    steps decodeMachine (rawLoop i (tokenBits t++w) out) (rawRoundClock i w.length out.length) =
      rawLoop (i+2) w (out++[t]) := by
  rw [rawRoundClock,steps_add,raw_decode_forward,raw_decode_backward]

#print axioms raw_bits_append
#print axioms raw_decode_forward
#print axioms raw_decode_backward
#print axioms rawRoundClock_eq
#print axioms raw_decode_round
end ATG.PaperIVToken1092
