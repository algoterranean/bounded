import PaperIVTokenExact1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091
open ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

theorem decode_preterminal (ts : List Token) :
    steps decodeMachine (initConfig decodeMachine (encodeTokens ts))
      (5*ts.length^2+12*ts.length+8)=
      atRight qFinish (.mark::(blanks (2*ts.length)++[.mark])) (.blank::symbols ts) := by
  have hc := decoderClock_closed 0 ts []
  rw [show 5*ts.length^2+12*ts.length+8=
      (2*(encodeTokens ts).length+6)+(decoderClock 0 ts []+(2*ts.length+2)) by
        rw [token_length,hc]; simp; ring,steps_add,setup,steps_add]
  change steps decodeMachine (steps decodeMachine (tokenLoop 0 ts []) (decoderClock 0 ts [])) _=_
  rw [decode_rounds]
  simp only [Nat.zero_add,List.nil_append]
  rw [decode_finish_prefix]

theorem decode_redirect {m : Nat} (M : TM m) (L R : List Symbol) :
    step (seq decodeMachine M) ⟨.running (liftFinLeft m qFinish),tapeAt L (.blank::R)⟩ =
      ⟨.running (liftFinRight 23 M.start),tapeAt (.blank::L) R⟩ := by
  rw [step_seq_redirect]
  · cases R <;> rfl
  · rfl

theorem native_decode_seq {m : Nat} (M : TM m) (ts : List Token) (k : Nat) :
    let c := steps M ⟨.running M.start,tapeAt (decodedLeft (2*ts.length)) (symbols ts)⟩ k
    steps (seq decodeMachine M) (initConfig (seq decodeMachine M) (encodeTokens ts))
      (5*ts.length^2+12*ts.length+9+k)=
      ⟨liftStateRight 23 c.state,c.tape⟩ := by
  dsimp only
  let start := initConfig decodeMachine (encodeTokens ts)
  have hs : initConfig (seq decodeMachine M) (encodeTokens ts)=
    ⟨liftStateLeft m start.state,start.tape⟩ := rfl
  have hm := steps_seq_left_match decodeMachine M start
    (5*ts.length^2+12*ts.length+8) (decode_running_before ts)
  have hp : steps decodeMachine start (5*ts.length^2+12*ts.length+8)=_ := decode_preterminal ts
  rw [hp] at hm
  rw [show 5*ts.length^2+12*ts.length+9+k=(5*ts.length^2+12*ts.length+8)+1+k by omega]
  rw [hs,steps_add,steps_succ,hm]
  change steps (seq decodeMachine M) (step (seq decodeMachine M)
    ⟨.running (liftFinLeft m qFinish),
      tapeAt (.mark::(blanks (2*ts.length)++[.mark])) (.blank::symbols ts)⟩) k=_
  rw [decode_redirect]
  exact steps_seq_right_match decodeMachine M
    ⟨.running M.start,tapeAt (decodedLeft (2*ts.length)) (symbols ts)⟩ k

def registerInput (x y : List Bool) : List Bool := encodeTokens (fieldTokens x y)
theorem fieldTokens_len (x y : List Bool) : (fieldTokens x y).length=x.length+y.length+3 := by
  simp [fieldTokens]
  omega

theorem registerInput_len (x y : List Bool) : (registerInput x y).length=2*(x.length+y.length+3) := by
  rw [registerInput,token_length,fieldTokens_len]

def decodePackClock (x y : List Bool) :=
  5*(fieldTokens x y).length^2+12*(fieldTokens x y).length+9 +
    (7*x.length^2+10*x.length+3)

def initialPrefix (x y : List Bool) := decodedLeft (2*(fieldTokens x y).length)

/-- A fixed native 44-state machine, starting from the ordinary binary
input initializer, creates all delimiters itself and executes the actual
quadratic marker-delimited packer. No external marker/tape setup. -/
theorem native_binary_pack (x y : List Bool) (h:x.length=y.length) :
    steps (seq decodeMachine packMachine)
      (initConfig (seq decodeMachine packMachine) (registerInput x y)) (decodePackClock x y)=
      ⟨.halted .accept,tapeAt (packedLeft (initialPrefix x y) x.length) (prepareRows x y)⟩ := by
  unfold decodePackClock registerInput
  rw [native_decode_seq packMachine (fieldTokens x y)]
  have he : (⟨.running packMachine.start,
        tapeAt (decodedLeft (2*(fieldTokens x y).length)) (symbols (fieldTokens x y))⟩ : Config 21)=
        loopTape (initialPrefix x y) 0 x y [] := by
    rw [fieldSymbols]
    rfl
  rw [he,pack_exact x y (initialPrefix x y) h]
  rfl

/-- Raw binary pair encoding → actual mark decoder → actual packer →
actual arithmetic pass. The three physical stages are genuine native
PNP compositions, not an abstract re-encoding between steps. -/
theorem native_binary_add (x y : List Bool) (h:x.length=y.length) :
    steps (seq decodeMachine (seq packMachine (scanMachine addRule)))
      (initConfig (seq decodeMachine (seq packMachine (scanMachine addRule))) (registerInput x y))
      (decodePackClock x y+3*x.length+1)=
      ⟨.halted .accept,
        (finishAt ((filledRows addRule x y false).reverse++packedLeft (initialPrefix x y) x.length)
          (addPass x y false).carry).tape⟩ := by
  unfold decodePackClock registerInput
  rw [show 5*(fieldTokens x y).length^2+12*(fieldTokens x y).length+9+
      (7*x.length^2+10*x.length+3)+3*x.length+1 =
      (5*(fieldTokens x y).length^2+12*(fieldTokens x y).length+9)+
        (7*x.length^2+13*x.length+4) by omega]
  rw [native_decode_seq (seq packMachine (scanMachine addRule)) (fieldTokens x y)]
  have hh : (⟨.running (seq packMachine (scanMachine addRule)).start,
        tapeAt (decodedLeft (2*(fieldTokens x y).length)) (symbols (fieldTokens x y))⟩ : Config (21+10))=
        rawPackConfig (initialPrefix x y) x y := by
    rw [fieldSymbols]
    rfl
  rw [hh,packed_native_add (initialPrefix x y) x y h]
  rfl

theorem native_binary_compare (x y : List Bool) (h:x.length=y.length) :
    (steps (seq decodeMachine (seq packMachine (scanMachine compareRule)))
      (initConfig (seq decodeMachine (seq packMachine (scanMachine compareRule))) (registerInput x y))
      (decodePackClock x y+3*x.length+1)).tape.head=.one ↔ decodeBits x<decodeBits y := by
  unfold decodePackClock registerInput
  rw [show 5*(fieldTokens x y).length^2+12*(fieldTokens x y).length+9+
      (7*x.length^2+10*x.length+3)+3*x.length+1 =
      (5*(fieldTokens x y).length^2+12*(fieldTokens x y).length+9)+
        (7*x.length^2+13*x.length+4) by omega]
  rw [native_decode_seq (seq packMachine (scanMachine compareRule)) (fieldTokens x y)]
  have hh : (⟨.running (seq packMachine (scanMachine compareRule)).start,
        tapeAt (decodedLeft (2*(fieldTokens x y).length)) (symbols (fieldTokens x y))⟩ : Config (21+10))=
        rawPackConfig (initialPrefix x y) x y := by
    rw [fieldSymbols]
    rfl
  rw [hh]
  exact packed_native_compare (initialPrefix x y) x y h

theorem binary_arith_clock_bound (x y : List Bool) :
    decodePackClock x y+3*x.length+1≤12*(registerInput x y).length^2+25*(registerInput x y).length+13 := by
  unfold decodePackClock
  rw [fieldTokens_len,registerInput_len]
  have h : x.length≤2*(x.length+y.length+3) := by omega
  have h' : x.length+y.length+3≤2*(x.length+y.length+3) := by omega
  have h2 := Nat.pow_le_pow_left h 2
  have h2' := Nat.pow_le_pow_left h' 2
  omega

#print axioms decode_preterminal
#print axioms decode_redirect
#print axioms native_decode_seq
#print axioms fieldTokens_len
#print axioms registerInput_len
#print axioms native_binary_pack
#print axioms native_binary_add
#print axioms native_binary_compare
#print axioms binary_arith_clock_bound
end ATG.PaperIVToken1092
