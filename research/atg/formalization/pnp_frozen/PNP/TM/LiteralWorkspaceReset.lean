import PNP.TM.LiteralOffset

/-! Restore the two unary literal-lookup fields after success or underflow.
Every move is charged: first fill the position register to its capacity,
then consume the remaining requests until the request machine restores them.
The assignment data and all exterior frames are unchanged. -/
namespace PNP.TM.LiteralWorkspaceReset

def resume (source : TM n) : HaltState → MachineState n
  | .accept => .running source.start
  | .reject => .halted .accept

def untilReject (source : TM n) : TM n where
  start := source.start
  transition := fun q s =>
    let tr := source.transition q s
    ⟨Subroutine.mapState id (resume source) tr.nextState, tr.write, tr.move⟩

theorem call (source : TM n) (input output : Tape) (budget : Nat) (result : HaltState)
    (h : steps source ⟨.running source.start, input⟩ budget = ⟨.halted result, output⟩) :
    ∃ t, t ≤ budget ∧ steps (untilReject source) ⟨.running source.start, input⟩ t =
      ⟨resume source result, output⟩ :=
  Subroutine.bounded_run source (untilReject source) id (resume source) (by intros; rfl) _ _ _ _ h

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def position : TM 7 := untilReject (PositionRegister.machine .right)

theorem position_run (spare index : Nat) (older data : List Symbol) :
    ∃ t, t ≤ (spare + 1) * (2 * (spare + index) + 5) ∧
      steps position ⟨.running position.start, PositionRegister.layout spare index older data⟩ t =
        ⟨.halted .accept, PositionRegister.layout 0 (spare + index) older data⟩ := by
  induction spare generalizing index with
  | zero =>
      obtain ⟨t, ht, hr⟩ := call (PositionRegister.machine .right) _ _ _ .reject
        (PositionRegister.right_full index older data)
      exact ⟨t, by simpa using ht, by simpa [resume] using hr⟩
  | succ spare ih =>
      obtain ⟨i, hi, hr⟩ := call (PositionRegister.machine .right) _ _ _ .accept
        (PositionRegister.right_exact spare index older data)
      obtain ⟨j, hj, hs⟩ := ih (index + 1)
      refine ⟨i + j, ?_, ?_⟩
      · rw [show spare + (index + 1) = spare + 1 + index by omega] at hj
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [Nat.add_assoc, Nat.add_comm 1 index] using chain hr hs

def requests : TM 10 := untilReject OffsetCounter.machine

theorem requests_run (used remaining spare index : Nat) (older data : List Symbol) :
    ∃ t, t ≤ (remaining + 1) * (2 * (index + spare + used + remaining) + 7) ∧
      steps requests ⟨.running requests.start, OffsetCounter.layout used remaining spare index older data⟩ t =
        ⟨.halted .accept, OffsetCounter.layout 0 (used + remaining) spare index older data⟩ := by
  induction remaining generalizing used with
  | zero =>
      obtain ⟨t, ht, hr⟩ := call OffsetCounter.machine _ _ _ .reject
        (OffsetCounter.exhausted used spare index older data)
      exact ⟨t, by simpa using ht, by simpa [resume] using hr⟩
  | succ remaining ih =>
      obtain ⟨i, hi, hr⟩ := call OffsetCounter.machine _ _ _ .accept
        (OffsetCounter.consume used remaining spare index older data)
      obtain ⟨j, hj, hs⟩ := ih (used + 1)
      refine ⟨i + j, ?_, ?_⟩
      · rw [show index + spare + (used + 1) + remaining =
            index + spare + used + (remaining + 1) by omega] at hj
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [Nat.add_assoc, Nat.add_comm 1 remaining] using chain hr hs

def machine : TM 17 := seq position requests

def time (length index : Nat) : Nat :=
  (length + 1) * (2 * length + 5) + (index + 1) * (2 * (length + index) + 7)

theorem run (used remaining spare index : Nat) (older data : List Symbol) :
    ∃ t, t ≤ time (spare + index) (used + remaining) ∧
      steps machine ⟨.running machine.start, OffsetCounter.layout used remaining spare index older data⟩ t =
        ⟨.halted .accept, OffsetCounter.layout 0 (used + remaining) 0 (spare + index) older data⟩ := by
  obtain ⟨i, hi, hr⟩ := position_run spare index (OffsetCounter.requests used remaining older) data
  obtain ⟨j, hj, hs⟩ := requests_run used remaining 0 (spare + index) older data
  obtain ⟨t, ht, he⟩ := seq_bounded_runs position requests _ _ _ i j .accept hr hs
  refine ⟨t, ?_, he⟩
  have hp := Nat.mul_le_mul_right (2 * (spare + index) + 5)
    (show spare + 1 ≤ spare + index + 1 by omega)
  have hq := Nat.mul_le_mul_right (2 * (spare + index + (used + remaining)) + 7)
    (show remaining + 1 ≤ used + remaining + 1 by omega)
  have hc : spare + index + 0 + used + remaining = spare + index + (used + remaining) := by omega
  rw [hc] at hj
  unfold time
  omega

end PNP.TM.LiteralWorkspaceReset
