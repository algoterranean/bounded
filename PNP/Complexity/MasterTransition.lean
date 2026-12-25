import PNP.Complexity.InstanceStart
import PNP.TM.RemoteTransition

/-!
# A selected canonical transition feeds the remote state decoder

Every semantically selected choice occurs as a complete unary field in the
canonical master. At that cursor the actual 73-state routine stores its next
state and returns its write/move instruction in finite control, preserving
the complete master and arbitrary following workspace. Its budget is measured
in the original master length. Finding the cursor by a TM is still required;
the occurrence theorem below is not a physical selection algorithm.
-/

namespace PNP.Complexity.MasterTransition

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP SegmentScan Tape

private theorem item_infix (c : PrefixCode α) (item : α) (items : List α) (h : item ∈ items) :
    c.encode item <:+: PrefixCode.encodeItems c items := by
  induction items with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.infix_append_left
    · exact List.infix_append_of_infix_right (ih h)

private theorem list_item_infix (c : PrefixCode α) (item : α) (items : List α) (h : item ∈ items) :
    c.encode item <:+: c.list.encode items :=
  List.infix_append_of_infix_right (item_infix c item items h)

private theorem row_field_infix (row : Row n) (s : Symbol) :
    (transitionCode n).list.encode (row.get s) <:+: (rowCode n).encode row := by
  cases s <;> simp only [Row.get, rowCode, PrefixCode.prod]
  · exact List.infix_append_left
  · exact List.infix_append_of_infix_right List.infix_append_left
  · exact List.infix_append_of_infix_right (List.infix_append_of_infix_right List.infix_append_left)
  · exact List.infix_append_of_infix_right (List.infix_append_of_infix_right List.infix_append_right)

/-- Membership in the selected choice list gives a complete encoded field in
    the actual canonical instance, with no alternative machine encoding. -/
theorem selected_infix (M : EffNTM n) (state : Fin n) (read : Symbol) (choice : Nat) (tr : Transition n)
    (h : (M.choices state read)[choice]? = some tr) (bits : BitString) (clock : Nat) :
    PrefixCode.encodeNat (encodeTransition tr) <:+: instanceCode.encode (⟨n, M⟩, bits, clock) := by
  have hchoice := list_item_infix (transitionCode n) tr (M.choices state read) (List.mem_of_getElem? h)
  have hrow := row_field_infix (rowOf M state) read
  have he : (rowOf M state).get read = M.choices state read := by cases read <;> rfl
  rw [he] at hrow
  have htable := list_item_infix (rowCode n) (rowOf M state) (List.ofFn (rowOf M))
    (List.mem_ofFn.mpr ⟨state, rfl⟩)
  have hdesc : (rowCode n).list.encode (List.ofFn (rowOf M)) <:+: encodeMachine ⟨n, M⟩ :=
    List.infix_append_right
  have hinstance : encodeMachine ⟨n, M⟩ <:+: instanceCode.encode (⟨n, M⟩, bits, clock) :=
    List.infix_append_left
  exact hchoice.trans (hrow.trans (htable.trans (hdesc.trans hinstance)))

def cursor (before after : BitString) (old : Nat) (tr : Transition n) (later : List Symbol) : Tape :=
  RemoteTransition.inputTape before old (encodeTransition tr) (after.map bitToSymbol ++ .mark :: later)

def masterTape (master : BitString) (state : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: RetainedStart.stateFrame state) (master.map bitToSymbol ++ .mark :: later)

/-- The whole encoded master, followed by arbitrary workspace, is preserved.
    The physical head returns to the master's first bit, not the replay anchor. -/
theorem master_run (master before after : BitString) (old : Nat) (tr : Transition n) (later : List Symbol) (input : Tape)
    (hsplit : before ++ PrefixCode.encodeNat (encodeTransition tr) ++ after = master)
    (hold : old ≤ master.length + 1) (hp : TapeEquiv input (cursor before after old tr later)) :
    ∃ k, k ≤ 80 * (master.length + 3) * (master.length + 3) ∧
      (steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ k).state =
        RemoteTransition.dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ k).tape
        (masterTape master (encodeMachineState tr.nextState) later) := by
  obtain ⟨k, hk, hs, ht⟩ := RemoteTransition.encoded_run before old tr (after.map bitToSymbol ++ .mark :: later) input hp
  have hl := congrArg List.length hsplit
  simp only [List.length_append, PrefixCode.encodeNat_length] at hl
  have hb := RemoteTransition.master_time_bound before old tr master.length (by omega) hold
  refine ⟨k, by omega, hs, ?_⟩
  have he : fromRight (.mark :: RetainedStart.stateFrame (encodeMachineState tr.nextState))
      (before.map bitToSymbol ++ List.replicate (encodeTransition tr) .one ++ .zero :: (after.map bitToSymbol ++ .mark :: later)) =
      masterTape master (encodeMachineState tr.nextState) later := by
    rw [← hsplit]
    simp [masterTape, PrefixCode.encodeNat, bitToSymbol, List.append_assoc]
  rw [he] at ht
  exact ht

/-- A genuine selected choice has a suitable cursor and the original-length
    budget. This supplies the decoder side of the selection/decoding boundary. -/
theorem selected_run (M : EffNTM n) (state : Fin n) (read : Symbol) (choice : Nat) (tr : Transition n)
    (h : (M.choices state read)[choice]? = some tr) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ before after,
      before ++ PrefixCode.encodeNat (encodeTransition tr) ++ after = instanceCode.encode (⟨n, M⟩, bits, clock) ∧
      ∀ input, TapeEquiv input (cursor before after state.val tr later) →
        ∃ k, k ≤ 80 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 3) *
          ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 3) ∧
          (steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ k).state =
            RemoteTransition.dispatch (RemoteTransition.instruction tr.write tr.move) ∧
          TapeEquiv (steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ k).tape
            (masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState tr.nextState) later) := by
  obtain ⟨before, after, he⟩ := selected_infix M state read choice tr h bits clock
  refine ⟨before, after, he, ?_⟩
  intro input hp
  have hn : n + 1 ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length := by
    simp only [instanceCode, PrefixCode.prod, machineCode, encodeMachine, List.length_append, PrefixCode.encodeNat_length]
    omega
  exact master_run _ before after state.val tr later input he (by have hs := state.isLt; omega) hp

end PNP.Complexity.MasterTransition
