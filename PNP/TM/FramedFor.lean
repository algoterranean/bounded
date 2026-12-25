import PNP.TM.FramedOutput
import PNP.TM.Subroutine

/-!
# A physical counted loop around a proved register-and-output body

`Body` contains an actual finite-state machine and its execution theorem.
Its `emit` and `runtime` fields are specifications: neither is called by the
loop machine. The finite controller uses only the body's transition table,
source marks and temporary source holes. A body must append its specified
word, add its fixed stride to the unary index, and restore the register anchor on every
prepared tape, preserving arbitrary exterior frames. A zero stride supports
source-preserving copying through another register.
-/

namespace PNP.TM.FramedFor

open PNP.Strings SegmentScan FramedOutput

structure Body (n : Nat) where
  machine : TM n
  emit : Nat → BitString
  stride : Nat := 1
  runtime : Nat → Nat → Nat
  runtime_mono : ∀ {i j a b}, i ≤ j → a ≤ b → runtime i a ≤ runtime j b
  run : ∀ index word spare leftFrame rightFrame,
    ∃ k, k ≤ runtime index word.length ∧
      steps machine ⟨.running machine.start,
        layout index word ((emit index).length + stride + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (index + stride) (word ++ emit index) (spare + 1) leftFrame rightFrame⟩

def output (B : Body n) (start : Nat) : Nat → BitString
  | 0 => []
  | count + 1 => B.emit start ++ output B (start + B.stride) count

def space (B : Body n) (start count : Nat) : Nat := count * B.stride + (output B start count).length

theorem output_length_le (B : Body n) (start count limit : Nat)
    (h : ∀ i, start ≤ i → i ≤ start + count * B.stride → (B.emit i).length ≤ limit) :
    (output B start count).length ≤ count * limit := by
  induction count generalizing start with
  | zero => simp [output]
  | succ count ih =>
      have hfirst := h start (Nat.le_refl _) (by omega)
      have hrest := ih (start + B.stride) (by
        intro i hi hj
        apply h i (by omega)
        have he : start + B.stride + count * B.stride = start + (count + 1) * B.stride := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        rwa [he] at hj)
      simp only [output, List.length_append, Nat.add_mul, Nat.one_mul]
      omega

theorem space_succ (B : Body n) (start count : Nat) :
    space B start (count + 1) = (B.emit start).length + B.stride + space B (start + B.stride) count := by
  simp only [space, output, List.length_append, Nat.add_mul, Nat.one_mul]
  omega

def cursorTape (used count index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (List.replicate used .one ++ .mark :: leftFrame)
    (List.replicate count .one ++ .mark :: (List.replicate index .one ++ .mark ::
      (word.map bitToSymbol ++ List.replicate capacity .blank ++ rightFrame)))

def inputTape (count index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight leftFrame (.mark :: (List.replicate count .one ++ .mark ::
    (List.replicate index .one ++ .mark ::
      (word.map bitToSymbol ++ List.replicate capacity .blank ++ rightFrame))))

def holeFrame (used remaining : Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate remaining .one ++ .blank :: (List.replicate used .one ++ .mark :: leftFrame)

def embed (q : Fin n) : Fin (n + 5) := ⟨q.val, by omega⟩
def control (q : Fin 5) : Fin (n + 5) := ⟨n + q.val, by omega⟩

def resume : HaltState → MachineState (n + 5)
  | .accept => .running (control 2)
  | .reject => .halted .reject

def controller (M : TM n) : TM (n + 5) where
  start := control 4
  transition := fun q s =>
    if h : q.val < n then
      let tr := M.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val - n, s with
    | 0, .one => ⟨.running (control 1), .blank, .right⟩
    | 0, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 1, .one => ⟨.running (control 1), .one, .right⟩
    | 1, .mark => ⟨.running (embed M.start), .mark, .stay⟩
    | 2, .mark => ⟨.running (control 3), .mark, .left⟩
    | 3, .one => ⟨.running (control 3), .one, .left⟩
    | 3, .blank => ⟨.running (control 0), .one, .right⟩
    | 4, .mark => ⟨.running (control 0), .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem controller_embedded_transition (M : TM n) (q : Fin n) (s : Symbol) :
    (controller M).transition (embed q) s =
      ⟨Subroutine.mapState embed resume (M.transition q s).nextState,
        (M.transition q s).write, (M.transition q s).move⟩ := by
  simp [controller, embed, q.isLt]

/-- Control states are disjoint from every embedded body state. -/
theorem controller_control_transition (M : TM n) (q : Fin 5) (s : Symbol) :
    (controller M).transition (control q) s =
      match q.val, s with
      | 0, .one => ⟨.running (control 1), .blank, .right⟩
      | 0, .mark => ⟨.halted .accept, .mark, .stay⟩
      | 1, .one => ⟨.running (control 1), .one, .right⟩
      | 1, .mark => ⟨.running (embed M.start), .mark, .stay⟩
      | 2, .mark => ⟨.running (control 3), .mark, .left⟩
      | 3, .one => ⟨.running (control 3), .one, .left⟩
      | 3, .blank => ⟨.running (control 0), .one, .right⟩
      | 4, .mark => ⟨.running (control 0), .mark, .right⟩
      | _, _ => ⟨.halted .reject, s, .stay⟩ := by
  simp [controller, control, show ¬ n + q.val < n by omega]

theorem controller_enter (M : TM n) (used remaining index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (controller M)
      ⟨.running (control 0), cursorTape used (remaining + 1) index word capacity leftFrame rightFrame⟩
      (remaining + 2) =
      ⟨.running (embed M.start), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩ := by
  let left := List.replicate used Symbol.one ++ .mark :: leftFrame
  let tail := .mark :: (List.replicate index .one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ rightFrame))
  have hstart := step_right (controller M) (control 0) .one .blank (.running (control 1)) left
    (List.replicate remaining .one ++ tail) (by rw [controller_control_transition])
  have hscan := scan_right (controller M) (control 1) id (List.replicate remaining .one) (.blank :: left) tail (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rw [controller_control_transition]; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hcall : steps (controller M)
      ⟨.running (control 1), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩ 1 =
      ⟨.running (embed M.start), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩ := by
    simp [steps, step, layout, fromRight, Tape.read, controller_control_transition, Tape.write, applyMove]
  have ht := chain (chain (j := 1) hstart hscan) hcall
  have htime : 1 + remaining + 1 = remaining + 2 := by omega
  rw [htime] at ht
  simpa [cursorTape, tail, left, List.replicate_succ] using ht

theorem controller_restore (M : TM n) (used remaining index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (controller M)
      ⟨.running (control 2), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩
      (remaining + 2) =
      ⟨.running (control 0), cursorTape (used + 1) remaining index word capacity leftFrame rightFrame⟩ := by
  let left := List.replicate used Symbol.one ++ .mark :: leftFrame
  let tail := List.replicate index Symbol.one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ rightFrame)
  have hstart := step_left (controller M) (control 2) .mark .mark (.running (control 3))
    (holeFrame used remaining leftFrame) tail (by rw [controller_control_transition])
  have hscan := scan_left (controller M) (control 3) id (List.replicate remaining .one) (.blank :: left) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rw [controller_control_transition]; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hhole := step_right (controller M) (control 3) .blank .one (.running (control 0)) left
    (List.replicate remaining .one ++ .mark :: tail) (by rw [controller_control_transition])
  have ht := chain (chain (j := 1) hstart hscan) (k := 1) hhole
  have htime : 1 + remaining + 1 = remaining + 2 := by omega
  rw [htime] at ht
  simpa [cursorTape, layout, tail, left, List.replicate_succ] using ht

/-- The same physical controller, specialized to an output-and-stride body. -/
def machine (B : Body n) : TM (n + 5) := controller B.machine

theorem embedded_transition (B : Body n) (q : Fin n) (s : Symbol) :
    (machine B).transition (embed q) s =
      ⟨Subroutine.mapState embed resume (B.machine.transition q s).nextState,
        (B.machine.transition q s).write, (B.machine.transition q s).move⟩ :=
  controller_embedded_transition B.machine q s

theorem control_transition (B : Body n) (q : Fin 5) (s : Symbol) :
    (machine B).transition (control q) s =
      match q.val, s with
      | 0, .one => ⟨.running (control 1), .blank, .right⟩
      | 0, .mark => ⟨.halted .accept, .mark, .stay⟩
      | 1, .one => ⟨.running (control 1), .one, .right⟩
      | 1, .mark => ⟨.running (embed B.machine.start), .mark, .stay⟩
      | 2, .mark => ⟨.running (control 3), .mark, .left⟩
      | 3, .one => ⟨.running (control 3), .one, .left⟩
      | 3, .blank => ⟨.running (control 0), .one, .right⟩
      | 4, .mark => ⟨.running (control 0), .mark, .right⟩
      | _, _ => ⟨.halted .reject, s, .stay⟩ :=
  controller_control_transition B.machine q s

theorem enter (B : Body n) (used remaining index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (machine B)
      ⟨.running (control 0), cursorTape used (remaining + 1) index word capacity leftFrame rightFrame⟩
      (remaining + 2) =
      ⟨.running (embed B.machine.start), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩ :=
  controller_enter B.machine used remaining index word capacity leftFrame rightFrame

theorem restore (B : Body n) (used remaining index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (machine B)
      ⟨.running (control 2), layout index word capacity (holeFrame used remaining leftFrame) rightFrame⟩
      (remaining + 2) =
      ⟨.running (control 0), cursorTape (used + 1) remaining index word capacity leftFrame rightFrame⟩ :=
  controller_restore B.machine used remaining index word capacity leftFrame rightFrame

theorem write_one (B : Body n) (used remaining index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ B.runtime index word.length + 2 * remaining + 4 ∧
      steps (machine B)
        ⟨.running (control 0), cursorTape used (remaining + 1) index word
          ((B.emit index).length + B.stride + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.running (control 0), cursorTape (used + 1) remaining (index + B.stride)
          (word ++ B.emit index) (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := B.run index word spare (holeFrame used remaining leftFrame) rightFrame
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run B.machine (machine B) embed resume
    (embedded_transition B) _ _ i .accept ht
  refine ⟨remaining + 2 + j + (remaining + 2), by omega, ?_⟩
  exact chain (chain (enter B used remaining index word ((B.emit index).length + B.stride + spare + 1) leftFrame rightFrame) hu)
    (restore B used remaining (index + B.stride) (word ++ B.emit index) (spare + 1) leftFrame rightFrame)

def iterationBound (B : Body n) (start count written : Nat) : Nat :=
  B.runtime (start + count * B.stride) (written + (output B start count).length) + 2 * count + 4

theorem loop_run (B : Body n) (used count start : Nat) (word : BitString) (spare budget : Nat)
    (leftFrame rightFrame : List Symbol) (hb : iterationBound B start count word.length ≤ budget) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps (machine B)
        ⟨.running (control 0), cursorTape used count start word (space B start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count * B.stride) (word ++ output B start count) (spare + 1)
          (List.replicate (used + count) .one ++ .mark :: leftFrame) rightFrame⟩ := by
  induction count generalizing used start word with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp [space, output, cursorTape, layout, steps, step, fromRight,
        Tape.read, control_transition, Tape.write, applyMove]
  | succ count ih =>
      have hnext : iterationBound B (start + B.stride) count (word ++ B.emit start).length ≤ budget := by
        simp only [iterationBound, output, List.length_append] at hb ⊢
        have hindex : start + B.stride + count * B.stride = start + (count + 1) * B.stride := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        rw [hindex]
        simp only [Nat.add_assoc] at hb ⊢
        omega
      obtain ⟨i, hi, ht⟩ := write_one B used count start word (space B (start + B.stride) count + spare) leftFrame rightFrame
      obtain ⟨j, hj, hu⟩ := ih (used + 1) (start + B.stride) (word ++ B.emit start) hnext
      have hmono := B.runtime_mono
        (show start ≤ start + (count + 1) * B.stride by omega)
        (show word.length ≤ word.length + (output B start (count + 1)).length by omega)
      have hicost : i ≤ budget := by
        simp only [iterationBound] at hb
        omega
      refine ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hc : space B start (count + 1) + spare + 1 =
            (B.emit start).length + B.stride + (space B (start + B.stride) count + spare) + 1 := by
          rw [space_succ]; omega
        rw [hc]
        have hr := chain ht hu
        simpa [output, List.append_assoc, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

/-- The complete dynamic loop, including entry from the outer left mark and
    the zero-count exit. The count remains intact behind the final anchor. -/
theorem run (B : Body n) (count start : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ count * iterationBound B start count word.length + 2 ∧
      steps (machine B)
        ⟨.running (machine B).start, inputTape count start word (space B start count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (start + count * B.stride) (word ++ output B start count) (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  have hstart : steps (machine B)
      ⟨.running (machine B).start, inputTape count start word (space B start count + spare + 1) leftFrame rightFrame⟩ 1 =
      ⟨.running (control 0), cursorTape 0 count start word (space B start count + spare + 1) leftFrame rightFrame⟩ := by
    have hs := step_right (machine B) (control 4) .mark .mark (.running (control 0)) leftFrame
      (List.replicate count .one ++ .mark :: (List.replicate start .one ++ .mark ::
        (word.map bitToSymbol ++ List.replicate (space B start count + spare + 1) .blank ++ rightFrame)))
      (by rw [control_transition])
    simpa [inputTape, cursorTape] using hs
  obtain ⟨k, hk, ht⟩ := loop_run B 0 count start word spare
    (iterationBound B start count word.length) leftFrame rightFrame (Nat.le_refl _)
  refine ⟨1 + k, by omega, ?_⟩
  simpa only [Nat.zero_add] using chain hstart ht

end PNP.TM.FramedFor
