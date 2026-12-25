import PNP.TM.FramedOutput
import PNP.TM.UnaryGrow
import PNP.TM.Subroutine

/-!
# Increment a framed unary register while preserving its binary output

The ten-state machine navigates to the right register mark, calls the actual
suffix-shifting `UnaryGrow` machine, and returns to the left register mark.
The framed extension below proves that two available blanks suffice, even
with arbitrary workspace immediately after them. One blank is consumed.
-/

namespace PNP.TM.FramedIncrement

open PNP.Strings SegmentScan FramedOutput

/-- The cursor is the right register mark; the left mark stays in its frame. -/
def cursorTape (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (List.replicate index .one ++ .mark :: leftFrame)
    (.mark :: (word.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame))

private theorem carry_transition (carry : Option Bool) (s : Symbol) :
    UnaryGrow.machine.transition (UnaryGrow.carryState carry) s =
      UnaryGrow.carryTransition carry s := by
  cases carry with
  | none => rfl
  | some b => cases b <;> rfl

/-- The physical carry operation stops before an arbitrary right frame. -/
theorem ripple (carry : Option Bool) (word : BitString) (left right : List Symbol) :
    steps UnaryGrow.machine ⟨.running (UnaryGrow.carryState carry),
      fromRight left (word.map bitToSymbol ++ .blank :: right)⟩ (word.length + 1) =
      ⟨.running 4,
        fromRight ((word.map bitToSymbol).reverse ++ UnaryGrow.carrySymbol carry :: left) right⟩ := by
  induction word generalizing carry left with
  | nil =>
      have hs := step_right UnaryGrow.machine (UnaryGrow.carryState carry) .blank
        (UnaryGrow.carrySymbol carry) (.running 4) left right (by
          rw [carry_transition]; rfl)
      simpa using hs
  | cons b word ih =>
      have hs := step_right UnaryGrow.machine (UnaryGrow.carryState carry) (bitToSymbol b)
        (UnaryGrow.carrySymbol carry) (.running (UnaryGrow.carryState (some b))) left
        (word.map bitToSymbol ++ .blank :: right) (by
          rw [carry_transition]; cases b <;> rfl)
      have ht := chain (j := 1) hs (ih (some b) (UnaryGrow.carrySymbol carry :: left))
      simpa [List.reverse_cons, List.append_assoc, UnaryGrow.carrySymbol, Nat.add_comm] using ht

theorem insert (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps UnaryGrow.machine ⟨.running 1,
      fromRight left (word.map bitToSymbol ++ List.replicate (spare + 2) .blank ++ right)⟩
      (2 * word.length + 3) =
      ⟨.halted .accept, fromRight left
        (.mark :: (word.map bitToSymbol ++ List.replicate (spare + 1) .blank ++ right))⟩ := by
  let tail := List.replicate spare Symbol.blank ++ right
  have hcarry := ripple none word left (.blank :: tail)
  have hturn := step_left UnaryGrow.machine 4 .blank .blank (.running 5)
    ((word.map bitToSymbol).reverse ++ .mark :: left) tail rfl
  have hback := scan_bits_left UnaryGrow.machine 5 word (.mark :: left) (.blank :: tail)
    (by intro b; cases b <;> rfl)
  have hhalt : steps UnaryGrow.machine
      ⟨.running 5, fromLeft (.mark :: left) (word.map bitToSymbol ++ .blank :: tail)⟩ 1 =
      ⟨.halted .accept, fromRight left (.mark :: (word.map bitToSymbol ++ .blank :: tail))⟩ := rfl
  have ht := chain (chain (chain hcarry (k := 1) hturn) hback) hhalt
  have htime : word.length + 1 + 1 + word.length + 1 = 2 * word.length + 3 := by omega
  rw [htime] at ht
  simpa [tail, List.replicate_succ, List.append_assoc] using ht

/-- The existing six-state shifter preserves both exterior frames exactly. -/
theorem grow (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps UnaryGrow.machine
      ⟨.running UnaryGrow.machine.start, cursorTape index word (spare + 2) leftFrame rightFrame⟩
      (2 * word.length + 4) =
      ⟨.halted .accept, cursorTape (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
  have hstart := step_right UnaryGrow.machine 0 .mark .one (.running 1)
    (List.replicate index .one ++ .mark :: leftFrame)
    (word.map bitToSymbol ++ List.replicate (spare + 2) .blank ++ rightFrame) rfl
  have ht := chain (j := 1) hstart
    (insert word spare (.one :: (List.replicate index .one ++ .mark :: leftFrame)) rightFrame)
  have htime : 1 + (2 * word.length + 3) = 2 * word.length + 4 := by omega
  rw [htime] at ht
  simpa [cursorTape, List.replicate_succ] using ht

def embed (q : Fin 6) : Fin 10 := ⟨q.val, by omega⟩

def resume : HaltState → MachineState 10
  | .accept => .running 8
  | .reject => .halted .reject

def machine : TM 10 where
  start := 6
  transition := fun q s =>
    if h : q.val < 6 then
      let tr := UnaryGrow.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 6, .mark => ⟨.running 7, .mark, .right⟩
    | 7, .one => ⟨.running 7, .one, .right⟩
    | 7, .mark => ⟨.running (embed UnaryGrow.machine.start), .mark, .stay⟩
    | 8, .mark => ⟨.running 9, .mark, .left⟩
    | 9, .one => ⟨.running 9, .one, .left⟩
    | 9, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 6) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (UnaryGrow.machine.transition q s).nextState,
        (UnaryGrow.machine.transition q s).write, (UnaryGrow.machine.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout index word spare leftFrame rightFrame⟩
      (index + 2) =
      ⟨.running (embed UnaryGrow.machine.start), cursorTape index word spare leftFrame rightFrame⟩ := by
  let tail := .mark :: (word.map bitToSymbol ++ List.replicate spare Symbol.blank ++ rightFrame)
  have hstart := step_right machine 6 .mark .mark (.running 7) leftFrame
    (List.replicate index .one ++ tail) rfl
  have hscan := scan_right machine 7 id (List.replicate index .one) (.mark :: leftFrame) tail (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hcall : steps machine ⟨.running 7, cursorTape index word spare leftFrame rightFrame⟩ 1 =
      ⟨.running (embed UnaryGrow.machine.start), cursorTape index word spare leftFrame rightFrame⟩ := rfl
  have ht := chain (chain (j := 1) hstart hscan) hcall
  have htime : 1 + index + 1 = index + 2 := by omega
  rw [htime] at ht
  simpa [layout, tail] using ht

theorem leave (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 8, cursorTape index word spare leftFrame rightFrame⟩
      (index + 2) = ⟨.halted .accept, layout index word spare leftFrame rightFrame⟩ := by
  let tail := word.map bitToSymbol ++ List.replicate spare Symbol.blank ++ rightFrame
  have hstart := step_left machine 8 .mark .mark (.running 9)
    (List.replicate index .one ++ .mark :: leftFrame) tail rfl
  have hscan := scan_left machine 9 id (List.replicate index .one) (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hhalt : steps machine
      ⟨.running 9, fromLeft (.mark :: leftFrame) (List.replicate index .one ++ .mark :: tail)⟩ 1 =
      ⟨.halted .accept, layout index word spare leftFrame rightFrame⟩ := rfl
  have ht := chain (chain (j := 1) hstart hscan) hhalt
  have htime : 1 + index + 1 = index + 2 := by omega
  rw [htime] at ht
  exact ht

/-- Increment the tape-stored index, shift the output, and restore the left
    cursor in linear time. The untouched blank after the output is explicit. -/
theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * index + 2 * word.length + 9 ∧
      steps machine ⟨.running machine.start, layout index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run UnaryGrow.machine machine embed resume
    embedded_transition _ _ _ .accept (grow index word spare leftFrame rightFrame)
  refine ⟨index + 2 + k + (index + 1 + 2), by omega, ?_⟩
  exact chain (chain (enter index word (spare + 2) leftFrame rightFrame) ht)
    (leave (index + 1) word (spare + 1) leftFrame rightFrame)

end PNP.TM.FramedIncrement
