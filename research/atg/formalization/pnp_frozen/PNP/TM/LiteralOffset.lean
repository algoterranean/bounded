import PNP.TM.OffsetCounter
import PNP.TM.Subroutine

/-! Compute the assignment offset m-j-1 using two on-tape unary fields.
The 24-state machine rejects j>=m. On success it restores j and retains
the position register's capacity, all assignment data and exterior frames.
Constructing the j and m fields from input is a separate operation. -/
namespace PNP.TM.LiteralOffset

open OffsetCounter

def requestState (q : Fin 10) : Fin 17 := ⟨q.val, by omega⟩
def positionState (q : Fin 7) : Fin 17 := ⟨10 + q.val, by omega⟩
def requestReturn : HaltState → MachineState 17
  | .accept => .running (positionState (PositionRegister.machine .left).start)
  | .reject => .halted .accept
def positionReturn : HaltState → MachineState 17
  | .accept => .running (requestState OffsetCounter.machine.start)
  | .reject => .halted .reject

def loop : TM 17 where
  start := requestState OffsetCounter.machine.start
  transition := fun q s =>
    if h : q.val < 10 then
      let tr := OffsetCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState requestState requestReturn tr.nextState, tr.write, tr.move⟩
    else
      let tr := (PositionRegister.machine .left).transition ⟨q.val - 10, by omega⟩ s
      ⟨Subroutine.mapState positionState positionReturn tr.nextState, tr.write, tr.move⟩

theorem request_transition (q : Fin 10) (s : Symbol) : loop.transition (requestState q) s =
    ⟨Subroutine.mapState requestState requestReturn (OffsetCounter.machine.transition q s).nextState,
      (OffsetCounter.machine.transition q s).write, (OffsetCounter.machine.transition q s).move⟩ := by
  simp [loop, requestState, q.isLt]

theorem position_transition (q : Fin 7) (s : Symbol) : loop.transition (positionState q) s =
    ⟨Subroutine.mapState positionState positionReturn ((PositionRegister.machine .left).transition q s).nextState,
      ((PositionRegister.machine .left).transition q s).write,
      ((PositionRegister.machine .left).transition q s).move⟩ := by
  simp [loop, positionState, show ¬ 10 + q.val < 10 by omega]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem one (used remaining spare index : Nat) (older data : List Symbol) :
    ∃ t, t ≤ 4 * (used + remaining + spare + index + 2) + 12 ∧
      steps loop ⟨.running loop.start, layout used (remaining + 1) spare (index + 1) older data⟩ t =
        ⟨.running loop.start, layout (used + 1) remaining (spare + 1) index older data⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run OffsetCounter.machine loop requestState requestReturn
    request_transition _ _ _ .accept (consume used remaining spare (index + 1) older data)
  obtain ⟨j, hj, hp⟩ := Subroutine.bounded_run (PositionRegister.machine .left) loop positionState positionReturn
    position_transition _ _ _ .accept (PositionRegister.left_exact spare index (requests (used + 1) remaining older) data)
  exact ⟨i + j, by omega, chain hr hp⟩

theorem loop_success (used remaining spare index : Nat) (older data : List Symbol) (h : remaining ≤ index) :
    ∃ t, t ≤ (remaining + 1) * (4 * (used + remaining + spare + index) + 12) ∧
      steps loop ⟨.running loop.start, layout used remaining spare index older data⟩ t =
        ⟨.halted .accept, layout 0 (used + remaining) (spare + remaining) (index - remaining) older data⟩ := by
  induction remaining generalizing used spare index with
  | zero =>
      obtain ⟨t, ht, hr⟩ := Subroutine.bounded_run OffsetCounter.machine loop requestState requestReturn
        request_transition _ _ _ .reject (exhausted used spare index older data)
      exact ⟨t, by simp only [Nat.zero_add, Nat.add_zero, Nat.one_mul]; omega,
        by simpa [requestReturn] using hr⟩
  | succ remaining ih =>
      cases index with
      | zero => omega
      | succ index =>
          obtain ⟨i, hi, hr⟩ := one used remaining spare index older data
          obtain ⟨j, hj, hs⟩ := ih (used + 1) (spare + 1) index (by omega)
          refine ⟨i + j, ?_, ?_⟩
          · have hc : used + 1 + remaining + (spare + 1) + index =
                used + (remaining + 1) + spare + (index + 1) := by omega
            rw [hc] at hj
            rw [Nat.add_mul, Nat.one_mul]
            have hc' : used + remaining + spare + index + 2 =
                used + (remaining + 1) + spare + (index + 1) := by omega
            rw [hc'] at hi
            omega
          · have ht := chain hr hs
            simpa only [Nat.add_assoc, Nat.add_comm 1 remaining, Nat.add_sub_add_right] using ht

theorem loop_failure (used remaining spare index : Nat) (older data : List Symbol) (h : index < remaining) :
    ∃ t, t ≤ (index + 1) * (4 * (used + remaining + spare + index) + 12) ∧
      steps loop ⟨.running loop.start, layout used remaining spare index older data⟩ t =
        ⟨.halted .reject, layout (used + index + 1) (remaining - index - 1) (spare + index) 0 older data⟩ := by
  induction index generalizing used remaining spare with
  | zero =>
      cases remaining with
      | zero => omega
      | succ remaining =>
          obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run OffsetCounter.machine loop requestState requestReturn
            request_transition _ _ _ .accept (consume used remaining spare 0 older data)
          obtain ⟨j, hj, hp⟩ := Subroutine.bounded_run (PositionRegister.machine .left) loop positionState positionReturn
            position_transition _ _ _ .reject (PositionRegister.left_empty spare (requests (used + 1) remaining older) data)
          exact ⟨i + j, by simp only [Nat.zero_add, Nat.add_zero, Nat.one_mul]; omega,
            by simpa [positionReturn] using chain hr hp⟩
  | succ index ih =>
      cases remaining with
      | zero => omega
      | succ remaining =>
          obtain ⟨i, hi, hr⟩ := one used remaining spare index older data
          obtain ⟨j, hj, hs⟩ := ih (used + 1) remaining (spare + 1) (by omega)
          refine ⟨i + j, ?_, ?_⟩
          · have hc : used + 1 + remaining + (spare + 1) + index =
                used + (remaining + 1) + spare + (index + 1) := by omega
            rw [hc] at hj
            rw [Nat.add_mul, Nat.one_mul]
            have hc' : used + remaining + spare + index + 2 =
                used + (remaining + 1) + spare + (index + 1) := by omega
            rw [hc'] at hi
            omega
          · have ht := chain hr hs
            simpa only [Nat.add_assoc, Nat.add_comm 1 index, Nat.add_sub_add_right] using ht

def machine : TM 24 := seq (PositionRegister.machine .left) loop

def time (length index : Nat) : Nat := 2 * length + 5 + (index + 1) * (4 * (index + length) + 12)

theorem valid (length index : Nat) (older data : List Symbol) (hi : index < length) :
    ∃ t, t ≤ time length index ∧
      steps machine ⟨.running machine.start, layout 0 index 0 length older data⟩ t =
        ⟨.halted .accept, layout 0 index (index + 1) (length - index - 1) older data⟩ := by
  cases length with
  | zero => omega
  | succ length =>
      have hp := PositionRegister.left_exact 0 length (requests 0 index older) data
      obtain ⟨t, ht, hr⟩ := loop_success 0 index 1 length older data (by omega)
      obtain ⟨k, hk, hs⟩ := seq_bounded_runs (PositionRegister.machine .left) loop _ _ _
        (2 * length + 7) t .accept hp hr
      refine ⟨k, ?_, ?_⟩
      · unfold time
        have hc : 0 + index + 1 + length = index + (length + 1) := by omega
        rw [hc] at ht
        omega
      · have he : length + 1 - index - 1 = length - index := by omega
        simpa only [Nat.zero_add, Nat.add_comm 1 index, he] using hs

def failureTape (length index : Nat) (older data : List Symbol) : Tape :=
  if length = 0 then layout 0 index 0 0 older data
  else layout length (index - length) length 0 older data

theorem invalid (length index : Nat) (older data : List Symbol) (hi : length ≤ index) :
    ∃ t, t ≤ time length index ∧
      steps machine ⟨.running machine.start, layout 0 index 0 length older data⟩ t =
        ⟨.halted .reject, failureTape length index older data⟩ := by
  cases length with
  | zero =>
      obtain ⟨t, ht, hr⟩ := seq_bounded_reject (PositionRegister.machine .left) loop _ _ _
        (PositionRegister.left_empty 0 (requests 0 index older) data)
      exact ⟨t, by unfold time; omega, hr⟩
  | succ length =>
      have hp := PositionRegister.left_exact 0 length (requests 0 index older) data
      obtain ⟨t, ht, hr⟩ := loop_failure 0 index 1 length older data (by omega)
      obtain ⟨k, hk, hs⟩ := seq_bounded_runs (PositionRegister.machine .left) loop _ _ _
        (2 * length + 7) t .reject hp hr
      refine ⟨k, ?_, ?_⟩
      · have hc : 0 + index + 1 + length = index + (length + 1) := by omega
        rw [hc] at ht
        have hb := Nat.mul_le_mul_right (4 * (index + (length + 1)) + 12)
          (show length + 1 ≤ index + 1 by omega)
        unfold time
        omega
      · have he : index - length - 1 = index - (length + 1) := by omega
        simpa only [failureTape, Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, Nat.add_comm 1 length, he] using hs

end PNP.TM.LiteralOffset
