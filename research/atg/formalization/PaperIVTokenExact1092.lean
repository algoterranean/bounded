import PaperIVTokenRound1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091

def decoderClock : Nat→List Token→List Token→Nat
  | i,t::ts,out =>
    decoderRoundClock i ts.length out.length+decoderClock (i+2) ts (out++[t])
  | _,[],_=>0

theorem decoderClock_closed (i : Nat) (ts out : List Token) :
    decoderClock i ts out=ts.length*(2*i+5*ts.length+2*out.length+6) := by
  induction ts generalizing i out with
  | nil=>simp [decoderClock]
  | cons t ts ih=>
    simp only [decoderClock,decoderRoundClock_eq,List.length_cons]
    rw [ih]
    simp
    ring

theorem decode_rounds (i : Nat) (ts out : List Token) :
    steps decodeMachine (tokenLoop i ts out) (decoderClock i ts out)=
      tokenLoop (i+2*ts.length) [] (out++ts) := by
  induction ts generalizing i out with
  | nil => simp [decoderClock]
  | cons t ts ih=>
    simp only [decoderClock,steps_add,List.length_cons]
    rw [decode_round,ih]
    congr 1
    · omega
    · simp [List.append_assoc]

def decodedLeft (i : Nat) : List Symbol := .blank::.mark::(blanks i++[.mark])

theorem decode_finish_prefix (i : Nat) (out : List Token) :
    steps decodeMachine (tokenLoop i [] out) (i+2)=
      atRight qFinish (.mark::(blanks i++[.mark])) (.blank::symbols out) := by
  rw [show i+2=1+i+1 by omega]
  unfold tokenLoop
  simp only [encodeTokens,List.flatMap_nil,bits,List.map_nil,List.nil_append,List.append_assoc,steps_add,one_step]
  rw [step_right decodeMachine _ _ _ _ _ _ rfl,skip_blanks,step_right decodeMachine _ _ _ _ _ _ rfl]

theorem decode_finish (i : Nat) (out : List Token) :
    steps decodeMachine (tokenLoop i [] out) (i+3)=
      ⟨.halted .accept,tapeAt (decodedLeft i) (symbols out)⟩ := by
  rw [show i+3=(i+2)+1 by omega,steps_add,one_step,decode_finish_prefix]
  unfold decodedLeft
  cases hs:symbols out <;> rfl

/-- The actual native binary-input initial configuration is decoded
in polynomial physical time, with every output token contiguous and
the head at its first symbol. The retained left prefix is explicit. -/
theorem decode_exact (ts : List Token) :
    steps decodeMachine (initConfig decodeMachine (encodeTokens ts))
      (5*ts.length^2+12*ts.length+9) =
      ⟨.halted .accept,tapeAt (decodedLeft (2*ts.length)) (symbols ts)⟩ := by
  have hc := decoderClock_closed 0 ts []
  rw [show 5*ts.length^2+12*ts.length+9=
      (2*(encodeTokens ts).length+6)+(decoderClock 0 ts []+(2*ts.length+3)) by
        rw [token_length,hc]; simp; ring,steps_add,setup,steps_add]
  change steps decodeMachine (steps decodeMachine (tokenLoop 0 ts []) (decoderClock 0 ts [])) _=_
  rw [decode_rounds]
  simp only [Nat.zero_add,List.nil_append]
  rw [decode_finish]

theorem decode_running_before (ts : List Token) (j : Nat) (hj:j≤5*ts.length^2+12*ts.length+8) :
    ∃ q,(steps decodeMachine (initConfig decodeMachine (encodeTokens ts)) j).state=.running q := by
  apply running_prefix_before _ _ _ _ hj
  have hc := decoderClock_closed 0 ts []
  rw [show 5*ts.length^2+12*ts.length+8=
      (2*(encodeTokens ts).length+6)+(decoderClock 0 ts []+(2*ts.length+2)) by
        rw [token_length,hc]; simp; ring,steps_add,setup,steps_add]
  change ∃ q,(steps decodeMachine (steps decodeMachine (tokenLoop 0 ts []) (decoderClock 0 ts [])) _).state=.running q
  rw [decode_rounds]
  simp only [Nat.zero_add,List.nil_append]
  rw [decode_finish_prefix]
  exact ⟨qFinish,rfl⟩

theorem decode_clock_input_bound (ts : List Token) :
    5*ts.length^2+12*ts.length+9 ≤ 5*(encodeTokens ts).length^2+12*(encodeTokens ts).length+9 := by
  rw [token_length]
  have h := Nat.pow_le_pow_left (show ts.length≤2*ts.length by omega) 2
  omega

#print axioms decoderClock_closed
#print axioms decode_rounds
#print axioms decode_finish_prefix
#print axioms decode_finish
#print axioms decode_exact
#print axioms decode_running_before
#print axioms decode_clock_input_bound
end ATG.PaperIVToken1092
