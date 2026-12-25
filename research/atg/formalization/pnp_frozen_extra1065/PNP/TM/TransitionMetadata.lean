import PNP.TM.FiniteDispatch
import PNP.TM.TransitionQuotient
import PNP.TM.UnaryRegisterProgram

/-! Decode a selected raw unary transition into three explicit unary fields:
next-state code, written-symbol code, and direction code. The original binary
master is preserved. All twelve residue branches are in one fixed machine. -/
namespace PNP.TM.TransitionMetadata

open PNP.Strings PNP.Complexity SegmentScan FramedOutput UnaryFieldOutput
open UnaryRegisterProgram

def program (r : Fin 12) : Program 0 :=
  .save (.offset (r.val/3) (.save (.offset (r.val%3) (.save .done))))

def retreat : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept,s,.left⟩

def root : TM 3 := seq retreat RemoteUnaryAppend.outward

def decodedTape (quotient : Nat) (word : BitString) (capacity : Nat) (right : List Symbol) : Tape :=
  fromRight (.mark :: RetainedStart.stateFrame quotient)
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right)

theorem root_run (quotient : Nat) (word : BitString) (spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ quotient+3 ∧ steps root
      ⟨.running root.start,decodedTape quotient word (spare+1) right⟩ k =
      ⟨.halted .accept,layout quotient word (spare+1) [] right⟩ := by
  have hs : steps retreat ⟨.running retreat.start,decodedTape quotient word (spare+1) right⟩ 1 =
      ⟨.halted .accept,FramedSourceLoop.marked
        (word.map bitToSymbol ++ List.replicate (spare+1) .blank ++ right)
        (RemoteUnaryAppend.innerFrame quotient [])⟩ := by
    cases word with
    | nil => simp [steps,step,retreat,decodedTape,RetainedStart.stateFrame,
        FramedSourceLoop.marked,RemoteUnaryAppend.innerFrame,List.replicate_succ,
        fromRight,Tape.write,Tape.read,applyMove,Tape.moveLeft]
    | cons b word => cases b <;> rfl
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs retreat RemoteUnaryAppend.outward _ _ _ 1 (quotient+2) .accept hs
    (FramedSourceLoop.outward_run quotient
      (word.map bitToSymbol ++ List.replicate (spare+1) .blank ++ right) [])
  exact ⟨k,by omega,ht⟩

def bodySize (r : Fin 12) : Nat := 3+UnaryRegisterProgram.size (program r)
def body (r : Fin 12) : TM (bodySize r) := seq root (UnaryRegisterProgram.machine (program r))

theorem body_bound : ∀ r, bodySize r ≤ 113 := by decide

def exits (q : Fin 64) : Option (Fin 12) :=
  if h : 52 ≤ q.val then some ⟨q.val-52,by omega⟩ else none

def machine : TM 1420 := FiniteDispatch.machine TransitionQuotient.machine exits body body_bound

theorem exits_done (r : Fin 12) : exits (TransitionQuotient.done r) = some r := by
  simp [exits,TransitionQuotient.done]

theorem exits_safe (q : Fin 64) (s : Symbol) (next : Fin 64)
    (h : (TransitionQuotient.machine.transition q s).nextState = .running next) : exits q = none := by
  by_cases hq : 52 ≤ q.val
  · have h1 : ¬q.val < 12 := by omega
    have h2 : ¬q.val < 16 := by omega
    have h3 : ¬q.val < 52 := by omega
    simp [TransitionQuotient.machine,h1,h2,h3] at h
  · simp [exits,hq]

def space (r : Fin 12) : Nat := r.val/3+r.val%3+3
def bodyRuntime (quotient written : Nat) (r : Fin 12) : Nat :=
  quotient+3+UnaryRegisterProgram.runtime (program r) [] quotient written

theorem program_eval (quotient : Nat) (r : Fin 12) :
    eval (program r) [] quotient = ([quotient,r.val/3,r.val%3],0) := by
  simp [program,eval]

theorem program_space (quotient : Nat) (r : Fin 12) :
    UnaryRegisterProgram.space (program r) [] quotient = space r := by
  simp only [program,UnaryRegisterProgram.space,space]
  omega

theorem body_run (quotient : Nat) (r : Fin 12) (word : BitString) (spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ bodyRuntime quotient word.length r ∧ steps (body r)
      ⟨.running (body r).start,decodedTape quotient word (space r+spare+1) right⟩ k =
      ⟨.halted .accept,tape [quotient,r.val/3,r.val%3] 0 word (spare+1) [] right⟩ := by
  obtain ⟨a,ha,ht⟩ := root_run quotient word (space r+spare) right
  obtain ⟨b,hb,hu⟩ := UnaryRegisterProgram.run (program r) [] quotient word spare [] right rfl
  rw [program_eval,program_space] at hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs root (UnaryRegisterProgram.machine (program r)) _ _ _ a b .accept ht hu
  exact ⟨k,by simp only [bodyRuntime]; omega,hr⟩

def master (before : BitString) (code : Nat) (after : BitString) : BitString :=
  before ++ List.replicate code true ++ false :: after

def inputTape (before : BitString) (code : Nat) (after : BitString)
    (capacity : Nat) (right : List Symbol) : Tape :=
  RetainedStart.copyTape before 0
    (List.replicate code .one ++ .zero :: (after.map bitToSymbol ++ List.replicate capacity .blank ++ right))

def runtime (before quotient written : Nat) (r : Fin 12) : Nat :=
  TransitionQuotient.time before quotient r.val+bodyRuntime quotient written r+1

/-- The residue is read from the raw input by the decoder; it is not supplied
to the machine's start state or its transition table. -/
theorem run (before after : BitString) (quotient : Nat) (r : Fin 12)
    (spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime before.length quotient (master before (12*quotient+r.val) after).length r ∧
      steps machine ⟨.running machine.start,
        inputTape before (12*quotient+r.val) after (space r+spare+1) right⟩ k =
        ⟨.halted .accept,tape [quotient,r.val/3,r.val%3] 0
          (master before (12*quotient+r.val) after) (spare+1) [] right⟩ := by
  have hd := TransitionQuotient.decode_exact before quotient r
    (after.map bitToSymbol ++ List.replicate (space r+spare+1) .blank ++ right)
  have hp := FiniteDispatch.prefix_run TransitionQuotient.machine exits body body_bound exits_safe
    _ _ _ _ hd
  have he : TransitionQuotient.outputTape before quotient r.val
      (after.map bitToSymbol ++ List.replicate (space r+spare+1) .blank ++ right) =
      decodedTape quotient (master before (12*quotient+r.val) after) (space r+spare+1) right := by
    simp [TransitionQuotient.outputTape,decodedTape,master,List.map_append,List.map_replicate,
      List.append_assoc,bitToSymbol]
  rw [he] at hp
  obtain ⟨a,ha,ht⟩ := body_run quotient r (master before (12*quotient+r.val) after) spare right
  obtain ⟨b,hb,hu⟩ := FiniteDispatch.exit_run TransitionQuotient.machine exits body body_bound
    (TransitionQuotient.done r) r (exits_done r) _ _ a .accept ht
  refine ⟨TransitionQuotient.time before.length quotient r.val+b,by simp only [runtime]; omega,?_⟩
  exact chain hp hu

def residue (code : Nat) : Fin 12 := ⟨code%12,Nat.mod_lt _ (by decide)⟩

/-- Every unary code is handled by the same fixed transition table. Validation
of its state code against the encoded machine's state count is a later step. -/
theorem run_code (before after : BitString) (code spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime before.length (code/12) (master before code after).length (residue code) ∧
      steps machine ⟨.running machine.start,
        inputTape before code after (space (residue code)+spare+1) right⟩ k =
        ⟨.halted .accept,tape [code/12,(code%12)/3,(code%12)%3] 0
          (master before code after) (spare+1) [] right⟩ := by
  have he : 12*(code/12)+(residue code).val = code := by
    dsimp [residue]; omega
  have hr := run before after (code/12) (residue code) spare right
  rw [he] at hr
  exact hr

theorem encoded_fields (tr : Transition n) :
    [Encoding.encodeTransition tr/12,(Encoding.encodeTransition tr%12)/3,
      (Encoding.encodeTransition tr%12)%3] =
      [Encoding.encodeMachineState tr.nextState,Encoding.encodeSymbol tr.write,Encoding.encodeDir tr.move] := by
  have hs := Encoding.encodeSymbol_lt tr.write
  have hd := Encoding.encodeDir_lt tr.move
  have hq : Encoding.encodeTransition tr/12 = Encoding.encodeMachineState tr.nextState := by
    dsimp [Encoding.encodeTransition]; omega
  have hw : (Encoding.encodeTransition tr%12)/3 = Encoding.encodeSymbol tr.write := by
    dsimp [Encoding.encodeTransition]; omega
  have hm : (Encoding.encodeTransition tr%12)%3 = Encoding.encodeDir tr.move := by
    dsimp [Encoding.encodeTransition]; omega
  rw [hq,hw,hm]

theorem run_transition (before after : BitString) (tr : Transition n) (spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime before.length (Encoding.encodeTransition tr/12)
        (master before (Encoding.encodeTransition tr) after).length (residue (Encoding.encodeTransition tr)) ∧
      steps machine ⟨.running machine.start,inputTape before (Encoding.encodeTransition tr) after
        (space (residue (Encoding.encodeTransition tr))+spare+1) right⟩ k =
        ⟨.halted .accept,tape [Encoding.encodeMachineState tr.nextState,Encoding.encodeSymbol tr.write,
          Encoding.encodeDir tr.move] 0 (master before (Encoding.encodeTransition tr) after) (spare+1) [] right⟩ := by
  simpa only [encoded_fields] using run_code before after (Encoding.encodeTransition tr) spare right

private theorem program_coefficients : ∀ r : Fin 12,
    (UnaryRegisterProgram.polynomial (program r)).length ≤ 6 ∧
      ∀ i : Fin 6, (UnaryRegisterProgram.polynomial (program r)).coef i.val ≤
        Polynomial.coef [192,30] i.val := by decide

theorem program_runtime_le (quotient written limit : Nat) (r : Fin 12)
    (h : quotient+written ≤ limit) :
    UnaryRegisterProgram.runtime (program r) [] quotient written ≤ 192+30*limit := by
  have hp := (UnaryRegisterProgram.bounds (program r) [] quotient written limit rfl (by simpa using h)).1
  have hc : ∀ i, (UnaryRegisterProgram.polynomial (program r)).coef i ≤ Polynomial.coef [192,30] i := by
    intro i
    by_cases hi : i < 6
    · exact (program_coefficients r).2 ⟨i,hi⟩
    · rw [Polynomial.coef_eq_zero_of_le_length _ i (by have := (program_coefficients r).1; omega)]
      exact Nat.zero_le _
  have he := Polynomial.eval_le_of_coef_le hc limit
  have ht := Nat.le_trans hp he
  simpa only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm limit 30] using ht

def polynomial : Polynomial := [222,101,15]

theorem runtime_le (before quotient written limit : Nat) (r : Fin 12)
    (hb : before ≤ limit) (hq : quotient ≤ limit) (hw : written ≤ limit) :
    runtime before quotient written r ≤ polynomial.eval limit := by
  have hp := program_runtime_le quotient written (2*limit) r (by omega)
  have hi : 2*before+13*quotient+39 ≤ 15*limit+39 := by omega
  have hm := Nat.mul_le_mul hq hi
  simp only [runtime,TransitionQuotient.time,bodyRuntime,polynomial,Polynomial.eval,
    Nat.mul_zero,Nat.add_zero,Nat.mul_add] at *
  have he : limit*(15*limit) = limit*(limit*15) := by rw [Nat.mul_comm 15 limit]
  have hr := r.isLt
  omega

theorem space_le (r : Fin 12) : space r ≤ 8 := by
  dsimp [space]; omega

theorem master_bounds (before after : BitString) (code : Nat) :
    before.length ≤ (master before code after).length ∧
      code/12 ≤ (master before code after).length := by
  simp only [master,List.length_append,List.length_replicate,List.length_cons]
  omega

/-- One polynomial in the length of the preserved raw binary master, uniform
over the selected transition and all twelve residue branches. -/
theorem run_code_polynomial (before after : BitString) (code spare : Nat) (right : List Symbol) :
    ∃ k, k ≤ polynomial.eval (master before code after).length ∧
      steps machine ⟨.running machine.start,
        inputTape before code after (space (residue code)+spare+1) right⟩ k =
        ⟨.halted .accept,tape [code/12,(code%12)/3,(code%12)%3] 0
          (master before code after) (spare+1) [] right⟩ := by
  obtain ⟨k,hk,ht⟩ := run_code before after code spare right
  obtain ⟨hb,hq⟩ := master_bounds before after code
  exact ⟨k,Nat.le_trans hk (runtime_le _ _ _ _ _ hb hq (Nat.le_refl _)),ht⟩

theorem input_blank_tail (before after : BitString) (code capacity : Nat) :
    Tape.TapeEquiv (inputTape before code after capacity []) (inputTape before code after 0 []) := by
  cases code with
  | zero =>
      refine ⟨rfl,Tape.ListEquiv.refl _,?_⟩
      simpa [inputTape,RetainedStart.copyTape,fromRight] using
        trailing_blanks_equiv (after.map bitToSymbol) capacity
  | succ code =>
      refine ⟨rfl,Tape.ListEquiv.refl _,?_⟩
      have ht := trailing_blanks_equiv (List.replicate code .one ++ .zero :: after.map bitToSymbol) capacity
      rw [List.append_assoc,List.cons_append] at ht
      simpa only [inputTape,RetainedStart.copyTape,fromRight,List.replicate_succ,List.append_assoc,
        List.cons_append,List.replicate_zero,List.append_nil] using ht

theorem run_blank_tail (before after : BitString) (code : Nat) :
    ∃ k, k ≤ polynomial.eval (master before code after).length ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape before code after 0 []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (tape [code/12,(code%12)/3,(code%12)%3] 0 (master before code after) 0 [] []) := by
  obtain ⟨k,hk,ht⟩ := run_code_polynomial before after code 0 []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (input_blank_tail before after code (space (residue code)+0+1)).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ [])⟩

end PNP.TM.TransitionMetadata
