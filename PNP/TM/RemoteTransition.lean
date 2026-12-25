import PNP.TM.RemoteStateClear
import PNP.TM.TransitionQuotient

/-!
# Load a next state and decode write/move from a remote transition field

The 73-state machine starts on a unary transition inside a binary master.
It clears the exterior state, computes the new state in groups of twelve,
and returns to the master's first bit. The write/move instruction survives
in finite control at a proved dispatch entry. The master prefix, transition
code, and arbitrary suffix are preserved, with no insertion or relocation.

This is the selected-cursor-to-state operation. Locating that cursor from
the replay anchor, checking a certificate index, classifying simulated halts,
and returning the decoded instruction to the simulated tape are separate.
-/

namespace PNP.TM.RemoteTransition

open PNP.Strings SegmentScan Tape Encoding

def machine : TM 73 := seq RemoteStateClear.machine TransitionQuotient.machine

def inputTape (before : BitString) (old code : Nat) (later : List Symbol) : Tape :=
  RemoteStateClear.inputTape before old (List.replicate code .one ++ .zero :: later)

def time (before old quotient remainder : Nat) : Nat :=
  2 * before + 2 * old + 5 + TransitionQuotient.time before quotient remainder

def dispatch (r : Fin 12) : MachineState 73 := liftStateRight 9 (.running (TransitionQuotient.done r))

theorem clear_field (before : BitString) (old code : Nat) (later : List Symbol) :
    steps RemoteStateClear.machine ⟨.running RemoteStateClear.machine.start, inputTape before old code later⟩
      (2 * before.length + 2 * old + 5) =
      ⟨.halted .accept, RemoteStateClear.outputTape before old (List.replicate code .one ++ .zero :: later)⟩ := by
  cases code with
  | zero => exact RemoteStateClear.clear_exact before old false later
  | succ code =>
    have ht := RemoteStateClear.clear_exact before old true (List.replicate code Symbol.one ++ Symbol.zero :: later)
    simp only [bitToSymbol] at ht
    simp only [inputTape, List.replicate_succ, List.cons_append]
    exact ht

/-- Both values are produced by the same fixed machine, from the actual code. -/
theorem decode_run (before : BitString) (old quotient : Nat) (r : Fin 12) (later : List Symbol) :
    ∃ k output, k ≤ time before.length old quotient r.val ∧
      steps machine ⟨.running machine.start, inputTape before old (12 * quotient + r.val) later⟩ k =
        ⟨dispatch r, output⟩ ∧ TapeEquiv output (TransitionQuotient.outputTape before quotient r.val later) := by
  let c := steps TransitionQuotient.machine ⟨.running TransitionQuotient.machine.start,
    RemoteStateClear.outputTape before old (List.replicate (12 * quotient + r.val) .one ++ .zero :: later)⟩
    (TransitionQuotient.time before.length quotient r.val)
  have he := steps_TapeEquiv TransitionQuotient.machine (.running TransitionQuotient.machine.start)
    (RemoteStateClear.output_equiv before old (List.replicate (12 * quotient + r.val) .one ++ .zero :: later))
    (TransitionQuotient.time before.length quotient r.val)
  rw [TransitionQuotient.decode_exact] at he
  have hc : c = ⟨.running (TransitionQuotient.done r), c.tape⟩ := by
    have hs : c.state = .running (TransitionQuotient.done r) := he.1
    rw [← hs]
  obtain ⟨k, hk, ht⟩ := seq_bounded_prefix RemoteStateClear.machine TransitionQuotient.machine _ _ _
    (2 * before.length + 2 * old + 5) (TransitionQuotient.time before.length quotient r.val)
    (.running (TransitionQuotient.done r)) (clear_field before old (12 * quotient + r.val) later) hc
  exact ⟨k, c.tape, hk, ht, he.2⟩

theorem decode_equiv (before : BitString) (old quotient : Nat) (r : Fin 12) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (inputTape before old (12 * quotient + r.val) later)) :
    ∃ k, k ≤ time before.length old quotient r.val ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch r ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (TransitionQuotient.outputTape before quotient r.val later) := by
  obtain ⟨k, output, hk, ht, he⟩ := decode_run before old quotient r later
  have hh := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at hh
  exact ⟨k, hk, hh.1, hh.2.trans he⟩

theorem dispatch_step (r : Fin 12) (tape : Tape) :
    step machine ⟨dispatch r, tape⟩ = ⟨.halted .accept, tape⟩ := by
  have ht := steps_seq_right_match RemoteStateClear.machine TransitionQuotient.machine
    ⟨.running (TransitionQuotient.done r), tape⟩ 1
  simpa only [steps_succ, steps_zero, TransitionQuotient.done_step, liftStateRight] using ht

/-- The default final transition halts; a replay controller must instead
    dispatch before that transition to retain the decoded instruction. -/
theorem halt_run (before : BitString) (old quotient : Nat) (r : Fin 12) (later : List Symbol) :
    ∃ k output, k ≤ time before.length old quotient r.val + 1 ∧
      steps machine ⟨.running machine.start, inputTape before old (12 * quotient + r.val) later⟩ k =
        ⟨.halted .accept, output⟩ ∧ TapeEquiv output (TransitionQuotient.outputTape before quotient r.val later) := by
  obtain ⟨k, output, hk, ht, he⟩ := decode_run before old quotient r later
  refine ⟨k + 1, output, by omega, ?_, he⟩
  rw [steps_add, ht]
  exact dispatch_step r output

def instruction (write : Symbol) (move : Direction) : Fin 12 :=
  ⟨encodeSymbol write * 3 + encodeDir move, by have hs := encodeSymbol_lt write; have hd := encodeDir_lt move; omega⟩

theorem instruction_write (write : Symbol) (move : Direction) :
    decodeSymbol ((instruction write move).val / 3) = some write := by
  have hd := encodeDir_lt move
  have h : (instruction write move).val / 3 = encodeSymbol write := by
    change (encodeSymbol write * 3 + encodeDir move) / 3 = encodeSymbol write
    omega
  rw [h]; exact encodeSymbol_decode write

theorem instruction_move (write : Symbol) (move : Direction) :
    decodeDir ((instruction write move).val % 3) = some move := by
  have hd := encodeDir_lt move
  have h : (instruction write move).val % 3 = encodeDir move := by
    change (encodeSymbol write * 3 + encodeDir move) % 3 = encodeDir move
    omega
  rw [h]; exact encodeDir_decode move

theorem encode_parts (tr : Transition n) :
    encodeTransition tr = 12 * encodeMachineState tr.nextState + (instruction tr.write tr.move).val := by
  simp only [encodeTransition, instruction, Nat.mul_comm (encodeMachineState tr.nextState) 12, Nat.add_assoc]

/-- Actual finite-control decoding and storage of the encoded transition's
    next state, including accept and reject codes. -/
theorem encoded_run (before : BitString) (old : Nat) (tr : Transition n) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (inputTape before old (encodeTransition tr) later)) :
    ∃ k, k ≤ time before.length old (encodeMachineState tr.nextState) (instruction tr.write tr.move).val ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch (instruction tr.write tr.move) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (fromRight (.mark :: RetainedStart.stateFrame (encodeMachineState tr.nextState))
          (before.map bitToSymbol ++ List.replicate (encodeTransition tr) .one ++ .zero :: later)) := by
  rw [encode_parts tr] at hp ⊢
  exact decode_equiv before old (encodeMachineState tr.nextState) (instruction tr.write tr.move) later input hp

theorem time_bound (before old quotient remainder : Nat) :
    time before old quotient remainder + 1 ≤
      20 * (before + old + 12 * quotient + remainder + 3) * (before + old + 12 * quotient + remainder + 3) := by
  let size := before + old + 12 * quotient + remainder + 3
  have hm := Nat.mul_le_mul (show quotient ≤ size by unfold size; omega)
    (show 2 * before + 13 * quotient + 39 ≤ 13 * size by unfold size; omega)
  have hl := Nat.mul_le_mul_left (4 * size) (show 1 ≤ size by unfold size; omega)
  have hb : 3 * before + 2 * old + 2 * remainder + 10 ≤ 4 * size := by unfold size; omega
  change time before old quotient remainder + 1 ≤ 20 * size * size
  simp only [time, TransitionQuotient.time, Nat.mul_one, Nat.mul_assoc] at hl ⊢
  have he : size * (13 * size) = 13 * (size * size) := by ac_rfl
  rw [he] at hm
  omega

/-- If the encoded field belongs to a master of length N, and the old state
    fits N+1, the complete operation has a quadratic bound in that original N. -/
theorem master_time_bound (before : BitString) (old : Nat) (tr : Transition n) (size : Nat)
    (hfield : before.length + encodeTransition tr + 1 ≤ size) (hold : old ≤ size + 1) :
    time before.length old (encodeMachineState tr.nextState) (instruction tr.write tr.move).val + 1 ≤
      80 * (size + 3) * (size + 3) := by
  have hb := time_bound before.length old (encodeMachineState tr.nextState) (instruction tr.write tr.move).val
  have hs : before.length + old + 12 * encodeMachineState tr.nextState + (instruction tr.write tr.move).val + 3 ≤ 2 * (size + 3) := by
    rw [encode_parts tr] at hfield
    omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hs) hs
  have he : 20 * (2 * (size + 3)) * (2 * (size + 3)) = 80 * (size + 3) * (size + 3) := by
    change _ = (20 * 2 * 2) * (size + 3) * (size + 3)
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hb hm

end PNP.TM.RemoteTransition
