import PNP.Complexity.ForwardNP.SimLayout

/-!
# Forward direction — Phase 04: moving the head flag (`swapMarkRight`/`swapMarkLeft`)

In the marked layout the ntm head is the floating `mark`. Simulating an ntm
head-move means moving the `mark` one *code* (two cells) left or right. The
primitive is swapping the `mark` with one adjacent cell, carrying the displaced
symbol in finite control:

- `swapMarkRight`:  `⟨L, mark, X :: rest⟩  ↦  ⟨X :: L, mark, rest⟩`   (3 steps)
- `swapMarkLeft`:   `⟨Y :: L, mark, rest⟩  ↦  ⟨L, mark, Y :: rest⟩`   (3 steps)

Applying each twice moves the `mark` past a full code.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- Swap the head `mark` with the cell to its right, carrying that cell.
    States: 0 (start) → 1 (over the right cell) → `2+symbol` (carry) → halt. -/
def swapMarkRight : TM 6 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    match q.val with
    | 0 => { nextState := MachineState.running ⟨1, by omega⟩, write := r, move := Direction.right }
    | 1 =>
        match r with
        | Symbol.zero  => { nextState := MachineState.running ⟨2, by omega⟩, write := Symbol.mark, move := Direction.left }
        | Symbol.one   => { nextState := MachineState.running ⟨3, by omega⟩, write := Symbol.mark, move := Direction.left }
        | Symbol.blank => { nextState := MachineState.running ⟨4, by omega⟩, write := Symbol.mark, move := Direction.left }
        | Symbol.mark  => { nextState := MachineState.running ⟨5, by omega⟩, write := Symbol.mark, move := Direction.left }
    | 2 => { nextState := MachineState.halted HaltState.accept, write := Symbol.zero,  move := Direction.right }
    | 3 => { nextState := MachineState.halted HaltState.accept, write := Symbol.one,   move := Direction.right }
    | 4 => { nextState := MachineState.halted HaltState.accept, write := Symbol.blank, move := Direction.right }
    | _ => { nextState := MachineState.halted HaltState.accept, write := Symbol.mark,  move := Direction.right }

/-- `swapMarkRight` moves the head `mark` one cell to the right, in 3 steps. -/
theorem swapMarkRight_run (L rest : List Symbol) (X : Symbol) :
    RunTo swapMarkRight ⟨L, Symbol.mark, X :: rest⟩ ⟨X :: L, Symbol.mark, rest⟩ := by
  have e0 : step swapMarkRight ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, X :: rest⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, X, rest⟩⟩ := by
    simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveRight]
  refine ⟨3, ?_, ?_⟩
  · show step swapMarkRight (step swapMarkRight
        (step swapMarkRight ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, X :: rest⟩⟩)) = _
    rw [e0]
    cases X <;>
      simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft, Tape.moveRight]
  · intro i hi
    rcases i with _ | _ | _ | i
    · exact ⟨_, rfl⟩
    · exact ⟨⟨1, by omega⟩, congrArg Config.state e0⟩
    · show ∃ q, (step swapMarkRight (step swapMarkRight
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.mark, X :: rest⟩⟩)).state
            = MachineState.running q
      rw [e0]
      cases X
      · exact ⟨⟨2, by omega⟩, by simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft]⟩
      · exact ⟨⟨3, by omega⟩, by simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft]⟩
      · exact ⟨⟨4, by omega⟩, by simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft]⟩
      · exact ⟨⟨5, by omega⟩, by simp [step, swapMarkRight, Tape.read, Tape.write, applyMove, Tape.moveLeft]⟩
    · omega

/-- Swap the head `mark` with the cell to its left, carrying that cell (mirror of
    `swapMarkRight`). -/
def swapMarkLeft : TM 6 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    match q.val with
    | 0 => { nextState := MachineState.running ⟨1, by omega⟩, write := r, move := Direction.left }
    | 1 =>
        match r with
        | Symbol.zero  => { nextState := MachineState.running ⟨2, by omega⟩, write := Symbol.mark, move := Direction.right }
        | Symbol.one   => { nextState := MachineState.running ⟨3, by omega⟩, write := Symbol.mark, move := Direction.right }
        | Symbol.blank => { nextState := MachineState.running ⟨4, by omega⟩, write := Symbol.mark, move := Direction.right }
        | Symbol.mark  => { nextState := MachineState.running ⟨5, by omega⟩, write := Symbol.mark, move := Direction.right }
    | 2 => { nextState := MachineState.halted HaltState.accept, write := Symbol.zero,  move := Direction.left }
    | 3 => { nextState := MachineState.halted HaltState.accept, write := Symbol.one,   move := Direction.left }
    | 4 => { nextState := MachineState.halted HaltState.accept, write := Symbol.blank, move := Direction.left }
    | _ => { nextState := MachineState.halted HaltState.accept, write := Symbol.mark,  move := Direction.left }

/-- `swapMarkLeft` moves the head `mark` one cell to the left, in 3 steps. -/
theorem swapMarkLeft_run (L rest : List Symbol) (Y : Symbol) :
    RunTo swapMarkLeft ⟨Y :: L, Symbol.mark, rest⟩ ⟨L, Symbol.mark, Y :: rest⟩ := by
  have e0 : step swapMarkLeft ⟨MachineState.running ⟨0, by omega⟩, ⟨Y :: L, Symbol.mark, rest⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨L, Y, Symbol.mark :: rest⟩⟩ := by
    simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveLeft]
  refine ⟨3, ?_, ?_⟩
  · show step swapMarkLeft (step swapMarkLeft
        (step swapMarkLeft ⟨MachineState.running ⟨0, by omega⟩, ⟨Y :: L, Symbol.mark, rest⟩⟩)) = _
    rw [e0]
    cases Y <;>
      simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveLeft, Tape.moveRight]
  · intro i hi
    rcases i with _ | _ | _ | i
    · exact ⟨_, rfl⟩
    · exact ⟨⟨1, by omega⟩, congrArg Config.state e0⟩
    · show ∃ q, (step swapMarkLeft (step swapMarkLeft
          ⟨MachineState.running ⟨0, by omega⟩, ⟨Y :: L, Symbol.mark, rest⟩⟩)).state
            = MachineState.running q
      rw [e0]
      cases Y
      · exact ⟨⟨2, by omega⟩, by simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveRight]⟩
      · exact ⟨⟨3, by omega⟩, by simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveRight]⟩
      · exact ⟨⟨4, by omega⟩, by simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveRight]⟩
      · exact ⟨⟨5, by omega⟩, by simp [step, swapMarkLeft, Tape.read, Tape.write, applyMove, Tape.moveRight]⟩
    · omega

end PNP.Complexity
