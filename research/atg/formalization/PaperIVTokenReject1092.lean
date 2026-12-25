import PaperIVTokenRawRound1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091

def BadSuffix (w : List Bool) : Prop :=
  (∃ a:Bool,w=[a]) ∨ ∃ tail,w=true::false::tail

theorem raw_classification (w : List Bool) :
    ∃ ts tail, w=encodeTokens ts++tail ∧ (tail=[] ∨ BadSuffix tail) := by
  induction w using List.twoStepInduction with
  | nil=>exact ⟨[],[],rfl,Or.inl rfl⟩
  | singleton a=>exact ⟨[],[a],rfl,Or.inr (Or.inl ⟨a,rfl⟩)⟩
  | cons_cons a b w ih=>
    obtain ⟨ts,tail,h,hbad⟩:=ih
    cases a <;> cases b
    · exact ⟨.zero::ts,tail,by simp [encodeTokens,tokenBits,h],hbad⟩
    · exact ⟨.one::ts,tail,by simp [encodeTokens,tokenBits,h],hbad⟩
    · exact ⟨[],true::false::w,rfl,Or.inr (Or.inr ⟨w,rfl⟩)⟩
    · exact ⟨.mark::ts,tail,by simp [encodeTokens,tokenBits,h],hbad⟩

def prefixClock : Nat→List Token→List Bool→List Token→Nat
  | i,t::ts,w,out=>rawRoundClock i (encodeTokens ts++w).length out.length+
      prefixClock (i+2) ts w (out++[t])
  | _,[],_,_=>0

theorem prefix_clock_closed (i : Nat) (ts : List Token) (w : List Bool) (out : List Token) :
    prefixClock i ts w out=ts.length*(2*i+5*ts.length+2*w.length+2*out.length+6) := by
  induction ts generalizing i out with
  | nil=>simp [prefixClock]
  | cons t ts ih=>
    simp only [prefixClock,rawRoundClock_eq,List.length_append,List.length_cons,token_length]
    rw [ih]
    simp
    ring

theorem decode_prefix (i : Nat) (ts : List Token) (w : List Bool) (out : List Token) :
    steps decodeMachine (rawLoop i (encodeTokens ts++w) out) (prefixClock i ts w out)=
      rawLoop (i+2*ts.length) w (out++ts) := by
  induction ts generalizing i out with
  | nil=>simp [prefixClock,encodeTokens]
  | cons t ts ih=>
    simp only [prefixClock,steps_add,List.length_cons]
    change steps decodeMachine (steps decodeMachine
      (rawLoop i ((tokenBits t++encodeTokens ts)++w) out)
      (rawRoundClock i (encodeTokens ts++w).length out.length)) _=_
    rw [List.append_assoc,raw_decode_round,ih]
    congr 1
    · omega
    · simp [List.append_assoc]

theorem bad_suffix_reject (i : Nat) (w : List Bool) (out : List Token) (h:BadSuffix w) :
    (steps decodeMachine (rawLoop i w out) (i+3)).state=.halted .reject := by
  unfold rawLoop
  rw [show i+3=1+i+2 by omega,steps_add,steps_add,one_step,
    step_right decodeMachine _ _ _ _ _ _ rfl]
  simp only [List.append_assoc]
  rw [skip_blanks]
  rcases h with ⟨a,rfl⟩|⟨tail,rfl⟩
  · cases a <;> rfl
  · rfl

theorem raw_decoder_reject (ts : List Token) (w : List Bool) (h:BadSuffix w) :
    (steps decodeMachine (initConfig decodeMachine (encodeTokens ts++w))
      ((2*(encodeTokens ts++w).length+6)+prefixClock 0 ts w []+(2*ts.length+3))).state=.halted .reject := by
  rw [show (2*(encodeTokens ts++w).length+6)+prefixClock 0 ts w []+(2*ts.length+3)=
    (2*(encodeTokens ts++w).length+6)+(prefixClock 0 ts w []+(2*ts.length+3)) by omega,
    steps_add,setup,steps_add]
  change (steps decodeMachine (steps decodeMachine (rawLoop 0 (encodeTokens ts++w) [])
    (prefixClock 0 ts w [])) _).state=_
  rw [decode_prefix]
  simp only [Nat.zero_add,List.nil_append]
  exact bad_suffix_reject _ _ _ h

/-- Every raw binary input is either a valid dated token stream with
the exact complete native decoded tape, or reaches rejecting halt
after its decoded prefix. Both claims concern actual PNP execution. -/
theorem raw_decoder_total (w : List Bool) :
    ∃ k, (steps decodeMachine (initConfig decodeMachine w) k).IsHalted := by
  obtain ⟨ts,tail,rfl,ht⟩:=raw_classification w
  rcases ht with rfl|ht
  · simp only [List.append_nil]
    exact ⟨_,.accept,by rw [decode_exact]⟩
  · exact ⟨_,.reject,raw_decoder_reject ts tail ht⟩

theorem malformed_clock_bound (ts : List Token) (w : List Bool) :
    (2*(encodeTokens ts++w).length+6)+prefixClock 0 ts w []+(2*ts.length+3) ≤
      7*(encodeTokens ts++w).length^2+12*(encodeTokens ts++w).length+9 := by
  rw [prefix_clock_closed]
  let L := (encodeTokens ts++w).length
  have hL : L=2*ts.length+w.length := by simp [L,token_length]
  have hp : ts.length≤L := by omega
  have hs : w.length≤L := by omega
  have hf : 2*0+5*ts.length+2*w.length+6≤7*L+6 := by omega
  have hm := Nat.mul_le_mul hp hf
  have hmul : L*(7*L+6)=7*L^2+6*L := by ring
  rw [hmul] at hm
  change 2*L+6+ts.length*(2*0+5*ts.length+2*w.length+6)+(2*ts.length+3)≤7*L^2+12*L+9
  omega

theorem raw_decoder_bounded (w : List Bool) :
    ∃ k≤7*w.length^2+12*w.length+9,
      (steps decodeMachine (initConfig decodeMachine w) k).IsHalted := by
  obtain ⟨ts,tail,rfl,ht⟩:=raw_classification w
  rcases ht with rfl|ht
  · simp only [List.append_nil]
    have hb := decode_clock_input_bound ts
    exact ⟨5*ts.length^2+12*ts.length+9,by omega,.accept,by rw [decode_exact]⟩
  · exact ⟨_,malformed_clock_bound ts tail,.reject,raw_decoder_reject ts tail ht⟩

#print axioms malformed_clock_bound
#print axioms raw_decoder_bounded
#print axioms raw_classification
#print axioms prefix_clock_closed
#print axioms decode_prefix
#print axioms bad_suffix_reject
#print axioms raw_decoder_reject
#print axioms raw_decoder_total
end ATG.PaperIVToken1092
