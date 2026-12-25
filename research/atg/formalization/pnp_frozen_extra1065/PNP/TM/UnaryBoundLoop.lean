import PNP.TM.UnaryGrow
import PNP.TM.BoundedUnary
import PNP.TM.Subroutine

/-!
# Retain a unary source while adding twelve bound cells per source cell

The loop starts on a source of ones, followed by an inner mark, the growing
bound, a cursor mark, and a binary suffix ending in blank space. Each source
one is temporarily blanked, twelve bound ones are inserted by a fixed
subroutine, and the source cell is restored. The hole records the return
position. No input-dependent count is compiled into finite control.
-/

namespace PNP.TM.UnaryBoundLoop

open PNP.Strings SegmentScan

def growTwelve : TM 73 := Repeat.machine UnaryGrow.machine 12

def embed (q : Fin 73) : Fin 79 := ⟨q.val, by omega⟩

def resume : HaltState → MachineState 79
  | .accept => .running 76
  | .reject => .halted .reject

def machine : TM 79 where
  start := 73
  transition := fun q s =>
    if h : q.val < 73 then
      let tr := growTwelve.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 73, .one => ⟨.running 74, .blank, .right⟩
    | 73, .mark => ⟨.halted .accept, .mark, .right⟩
    | 74, .one => ⟨.running 74, .one, .right⟩
    | 74, .mark => ⟨.running 75, .mark, .right⟩
    | 75, .one => ⟨.running 75, .one, .right⟩
    | 75, .mark => ⟨.running (embed growTwelve.start), .mark, .stay⟩
    | 76, .mark => ⟨.running 77, .mark, .left⟩
    | 77, .one => ⟨.running 77, .one, .left⟩
    | 77, .mark => ⟨.running 78, .mark, .left⟩
    | 78, .one => ⟨.running 78, .one, .left⟩
    | 78, .blank => ⟨.running 73, .one, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 73) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (growTwelve.transition q s).nextState,
        (growTwelve.transition q s).write, (growTwelve.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

def layout (used count bound : Nat) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate used .one ++ .mark :: leftFrame)
    (List.replicate count .one ++ .mark :: (List.replicate bound .one ++
      .mark :: (suffix.map bitToSymbol ++ [.blank])))

def holeFrame (used remaining : Nat) (leftFrame : List Symbol) : List Symbol :=
  .mark :: (List.replicate remaining .one ++ .blank ::
    (List.replicate used .one ++ .mark :: leftFrame))

def outputTape (count bound : Nat) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  BoundedUnary.layout 0 bound 0 (suffix.map bitToSymbol ++ [.blank])
    (List.replicate count .one ++ .mark :: leftFrame)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- Travel from the next source cell to the growing bound's cursor. -/
theorem enter (used remaining bound : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) bound suffix leftFrame⟩
      (remaining + bound + 3) =
      ⟨.running (embed growTwelve.start), UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩ := by
  let sourceLeft := List.replicate used Symbol.one ++ .mark :: leftFrame
  let tail := .mark :: (suffix.map bitToSymbol ++ [Symbol.blank])
  have hstart := step_right machine 73 .one .blank (.running 74) sourceLeft
    (List.replicate remaining .one ++ .mark :: (List.replicate bound .one ++ tail)) rfl
  have hsource := scan_right machine 74 id (List.replicate remaining .one) (.blank :: sourceLeft)
    (.mark :: (List.replicate bound .one ++ tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hsep := step_right machine 74 .mark .mark (.running 75)
    (List.replicate remaining .one ++ .blank :: sourceLeft) (List.replicate bound .one ++ tail) rfl
  have hbound := scan_right machine 75 id (List.replicate bound .one)
    (holeFrame used remaining leftFrame) tail (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hcall : steps machine ⟨.running 75, UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩ 1 =
      ⟨.running (embed growTwelve.start), UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩ := by rfl
  have hfirst : steps machine ⟨.running machine.start, layout used (remaining + 1) bound suffix leftFrame⟩
      (1 + remaining + 1) =
      ⟨.running 75, fromRight (holeFrame used remaining leftFrame) (List.replicate bound .one ++ tail)⟩ := by
    have hs := chain (j := 1) hstart hsource
    simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hs
    have ht := chain hs (k := 1) hsep
    simpa [layout, sourceLeft, tail, holeFrame, List.replicate_succ] using ht
  have hnext : steps machine
      ⟨.running 75, fromRight (holeFrame used remaining leftFrame) (List.replicate bound .one ++ tail)⟩ bound =
      ⟨.running 75, UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩ := by
    simpa [UnaryGrow.cursorTape, tail] using hbound
  have ht := chain (chain hfirst hnext) hcall
  have htime : 1 + remaining + 1 + bound + 1 = remaining + bound + 3 := by omega
  rwa [htime] at ht

/-- Return to the temporary source hole and restore its one. -/
theorem restore (used remaining bound : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running 76, UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩
      (bound + remaining + 3) =
      ⟨.running machine.start, layout (used + 1) remaining bound suffix leftFrame⟩ := by
  let sourceLeft := List.replicate used Symbol.one ++ .mark :: leftFrame
  let tail := .mark :: (suffix.map bitToSymbol ++ [Symbol.blank])
  have hcursor := step_left machine 76 .mark .mark (.running 77)
    (List.replicate bound .one ++ holeFrame used remaining leftFrame) (suffix.map bitToSymbol ++ [.blank]) rfl
  have hbound := scan_left machine 77 id (List.replicate bound .one)
    (holeFrame used remaining leftFrame) tail (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hsep := step_fromLeft machine 77 .mark .mark (.running 78)
    (List.replicate remaining .one ++ .blank :: sourceLeft)
    (List.replicate bound .one ++ tail) rfl
  have hsource := scan_left machine 78 id (List.replicate remaining .one) (.blank :: sourceLeft)
    (.mark :: (List.replicate bound .one ++ tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hhole := step_right machine 78 .blank .one (.running 73) sourceLeft
    (List.replicate remaining .one ++ .mark :: (List.replicate bound .one ++ tail)) rfl
  have hmid : steps machine
      ⟨.running 76, UnaryGrow.cursorTape bound suffix (holeFrame used remaining leftFrame)⟩ (1 + bound + 1) =
      ⟨.running 78, fromLeft (List.replicate remaining .one ++ .blank :: sourceLeft)
        (.mark :: (List.replicate bound .one ++ tail))⟩ := by
    have hb := chain (j := 1) hcursor hbound
    simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hb
    have ht := chain hb (k := 1) hsep
    simpa [UnaryGrow.cursorTape, holeFrame, sourceLeft, tail] using ht
  have hback := chain hmid (by simpa using hsource)
  have ht := chain hback (k := 1) hhole
  have htime : 1 + bound + 1 + remaining + 1 = bound + remaining + 3 := by omega
  rw [htime] at ht
  simpa [layout, List.replicate_succ, sourceLeft, tail] using ht

theorem grow_source_cell (used remaining bound : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 2 * remaining + 2 * bound + 24 * suffix.length + 67 ∧
      steps machine ⟨.running machine.start, layout used (remaining + 1) bound suffix leftFrame⟩ k =
        ⟨.running machine.start, layout (used + 1) remaining (bound + 12) suffix leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := UnaryGrow.repeat_run 12 bound suffix (holeFrame used remaining leftFrame)
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run growTwelve machine embed resume embedded_transition _ _ i .accept ht
  refine ⟨remaining + bound + 3 + j + (bound + 12 + remaining + 3), ?_,
    chain (chain (enter used remaining bound suffix leftFrame) hu) (restore used remaining (bound + 12) suffix leftFrame)⟩
  omega

/-- The dynamic source count is consumed by scanning, while its contents are
    retained. All suffix shifts and round trips enter the budget. -/
theorem loop_run (used count bound : Nat) (suffix : BitString) (leftFrame : List Symbol)
    (budget : Nat) (hb : 2 * (count + bound + 12 * count + 12 * suffix.length + 34) ≤ budget) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps machine ⟨.running machine.start, layout used count bound suffix leftFrame⟩ k =
        ⟨.halted .accept, outputTape (used + count) (bound + 12 * count) suffix leftFrame⟩ := by
  induction count generalizing used bound with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.add_zero, Nat.mul_zero]
      simpa [layout, outputTape, BoundedUnary.layout] using
        step_right machine 73 .mark .mark (.halted .accept)
          (List.replicate used .one ++ .mark :: leftFrame)
          (List.replicate bound .one ++ .mark :: (suffix.map bitToSymbol ++ [.blank])) rfl
  | succ count ih =>
      obtain ⟨i, hi, ht⟩ := grow_source_cell used count bound suffix leftFrame
      obtain ⟨j, hj, hu⟩ := ih (used + 1) (bound + 12) (by omega)
      refine ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using chain ht hu

end PNP.TM.UnaryBoundLoop
