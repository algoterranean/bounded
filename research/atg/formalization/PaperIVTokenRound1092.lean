import PaperIVTokenScans1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091

def tokenLoop (i : Nat) (ts out : List Token) : Config 23 :=
  atRight qLoop [] (.mark::(blanks i++bits (encodeTokens ts)++.mark::.blank::symbols out))

def decoderForwardClock (i n o : Nat) := 1+i+2+2*n+1+1+o+1
def decoderBackClock (i n o : Nat) := o+1+1+(i+2+2*n)+1

theorem raw_token_cons (t : Token) (ts : List Token) :
    bits (encodeTokens (t::ts))=bits (tokenBits t)++bits (encodeTokens ts) := by
  change bits (tokenBits t++encodeTokens ts)=_
  simp [bits]

theorem decode_forward (i : Nat) (t : Token) (ts out : List Token) :
    steps decodeMachine (tokenLoop i (t::ts) out) (decoderForwardClock i ts.length out.length) =
      atLeft qRetOut ((symbols out).reverse++
        .blank::.mark::((blanks (i+2)++bits (encodeTokens ts)).reverse++[.mark])) [tokenSym t] := by
  unfold tokenLoop decoderForwardClock
  rw [raw_token_cons]
  simp only [List.append_assoc,steps_add,one_step]
  rw [step_right decodeMachine _ _ _ _ _ _ rfl,skip_blanks,read_token]
  have hs := seek_bits t (encodeTokens ts) (.blank::.blank::(blanks i++[.mark]))
    (.mark::.blank::symbols out)
  rw [token_length] at hs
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

theorem decode_backward (i : Nat) (t : Token) (ts out : List Token) :
    steps decodeMachine
      (atLeft qRetOut ((symbols out).reverse++
        .blank::.mark::((blanks (i+2)++bits (encodeTokens ts)).reverse++[.mark])) [tokenSym t])
      (decoderBackClock i ts.length out.length) =
      tokenLoop (i+2) ts (out++[t]) := by
  unfold decoderBackClock
  rw [show out.length+1+1+(i+2+2*ts.length)+1=
    out.length+(1+(1+((i+2+2*ts.length)+1))) by omega]
  rw [steps_add,return_output_scan]
  rw [steps_add,one_step,step_left decodeMachine _ _ _ _ _ _ rfl]
  rw [steps_add,one_step,step_left decodeMachine _ _ _ _ _ _ rfl]
  have hr := return_raw_scan (i+2) (encodeTokens ts) [.mark] (.mark::.blank::(symbols out++[tokenSym t]))
  rw [token_length] at hr
  rw [steps_add,hr,one_step]
  change step decodeMachine (atRight qRetRaw [] (.mark::(blanks (i+2)++bits (encodeTokens ts)++
    .mark::.blank::(symbols out++[tokenSym t]))))=_
  rw [stay decodeMachine _ _ _ _ _ _ rfl]
  simp [tokenLoop,symbols,List.append_assoc]

def decoderRoundClock (i n o : Nat) := decoderForwardClock i n o+decoderBackClock i n o

theorem decoderRoundClock_eq (i n o : Nat) :
    decoderRoundClock i n o=2*i+4*n+2*o+11 := by
  unfold decoderRoundClock decoderForwardClock decoderBackClock
  omega

theorem decode_round (i : Nat) (t : Token) (ts out : List Token) :
    steps decodeMachine (tokenLoop i (t::ts) out) (decoderRoundClock i ts.length out.length) =
      tokenLoop (i+2) ts (out++[t]) := by
  rw [decoderRoundClock,steps_add,decode_forward,decode_backward]

#print axioms raw_token_cons
#print axioms decode_forward
#print axioms decode_backward
#print axioms decoderRoundClock_eq
#print axioms decode_round
end ATG.PaperIVToken1092
