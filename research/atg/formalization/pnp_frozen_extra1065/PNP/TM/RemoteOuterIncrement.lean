import PNP.TM.FramedOuterIncrement
import PNP.TM.RemoteAdd

/-! Increment the first of three unary registers while preserving the two
inner registers, binary output, and both exterior frames. The fixed 32-state
machine shifts a hole through exactly three fields; all register values are
tape data. -/

namespace PNP.TM.RemoteOuterIncrement

open PNP.Strings SegmentScan FramedOutput

def fields (middle index : Nat) (word : BitString) : List (List Symbol) :=
  [(word.map bitToSymbol).reverse, List.replicate index .one, List.replicate middle .one]

theorem fields_clean (middle index : Nat) (word : BitString) : FixedFrameScan.Clean (fields middle index word) := by
  intro field hf s hs
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide

def embed (q : Fin 24) : Fin 32 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 32
  | .accept => .running 29
  | .reject => .halted .reject

def machine : TM 32 where
  start := 24
  transition := fun q s =>
    if h : q.val < 24 then
      let tr := (FieldHoleShift.machine 3).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 24, .mark => ⟨.running 25, .mark, .right⟩
    | 25, .one => ⟨.running 25, .one, .right⟩
    | 25, .mark => ⟨.running 26, .mark, .right⟩
    | 26, .one => ⟨.running 26, .one, .right⟩
    | 26, .mark => ⟨.running 27, .mark, .right⟩
    | 27, .one => ⟨.running 27, .one, .right⟩
    | 27, .mark => ⟨.running 28, .mark, .right⟩
    | 28, .zero | 28, .one => ⟨.running 28, s, .right⟩
    | 28, .blank => ⟨.running (embed (FieldHoleShift.machine 3).start), .blank, .stay⟩
    | 29, .mark => ⟨.running 30, .mark, .left⟩
    | 30, .blank => ⟨.running 31, .one, .left⟩
    | 31, .one => ⟨.running 31, .one, .left⟩
    | 31, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 24) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume ((FieldHoleShift.machine 3).transition q s).nextState,
        ((FieldHoleShift.machine 3).transition q s).write, ((FieldHoleShift.machine 3).transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (count middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start, RemoteAdd.inputTape count middle index word (spare + 1) left right⟩
      (count + middle + index + word.length + 5) =
      ⟨.running (embed (FieldHoleShift.machine 3).start),
        fromRight (FieldHoleShift.word (fields middle index word) ++ (List.replicate count .one ++ .mark :: left))
          (.blank :: (List.replicate spare .blank ++ right))⟩ := by
  let rest := word.map bitToSymbol ++ .blank :: (List.replicate spare .blank ++ right)
  let tail := List.replicate index Symbol.one ++ .mark :: rest
  have h0 := step_right machine 24 .mark .mark (.running 25) left
    (List.replicate count .one ++ .mark :: (List.replicate middle .one ++ .mark :: tail)) rfl
  have h1 := scan_right machine 25 id (List.replicate count .one) (.mark :: left)
    (.mark :: (List.replicate middle .one ++ .mark :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_right machine 25 .mark .mark (.running 26) (List.replicate count .one ++ .mark :: left)
    (List.replicate middle .one ++ .mark :: tail) rfl
  have h3 := scan_right machine 26 id (List.replicate middle .one) (.mark :: (List.replicate count .one ++ .mark :: left))
    (.mark :: tail) (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 := step_right machine 26 .mark .mark (.running 27)
    (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left)) tail rfl
  have h5 := scan_right machine 27 id (List.replicate index .one)
    (.mark :: (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left)))
    (.mark :: rest) (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h5
  have h6 := step_right machine 27 .mark .mark (.running 28)
    (List.replicate index .one ++ .mark :: (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left))) rest rfl
  have h7 := scan_bits_right machine 28 word
    (.mark :: (List.replicate index .one ++ .mark :: (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left))))
    (.blank :: (List.replicate spare .blank ++ right)) (by intro b; cases b <;> rfl)
  have h8 : steps machine ⟨.running 28,
      fromRight ((word.map bitToSymbol).reverse ++ .mark :: (List.replicate index .one ++ .mark :: (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left))))
        (.blank :: (List.replicate spare .blank ++ right))⟩ 1 =
      ⟨.running (embed (FieldHoleShift.machine 3).start),
        fromRight ((word.map bitToSymbol).reverse ++ .mark :: (List.replicate index .one ++ .mark :: (List.replicate middle .one ++ .mark :: (List.replicate count .one ++ .mark :: left))))
          (.blank :: (List.replicate spare .blank ++ right))⟩ := rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6) h7) h8
  simpa [RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, fields, FieldHoleShift.word, rest, tail, List.append_assoc,
    List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem leave (count middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running 29,
      fromRight (.blank :: (List.replicate count .one ++ .mark :: left))
        ((FieldHoleShift.word (fields middle index word)).reverse ++ List.replicate spare .blank ++ right)⟩ (count + 3) =
      ⟨.halted .accept, RemoteAdd.inputTape (count + 1) middle index word spare left right⟩ := by
  let rest := List.replicate middle Symbol.one ++ .mark :: (List.replicate index Symbol.one ++ .mark :: (word.map bitToSymbol ++ List.replicate spare .blank ++ right))
  have h0 := step_left machine 29 .mark .mark (.running 30) (.blank :: (List.replicate count .one ++ .mark :: left)) rest rfl
  have h1 := step_fromLeft machine 30 .blank .one (.running 31) (List.replicate count .one ++ .mark :: left) (.mark :: rest) rfl
  have h2 := scan_left machine 31 id (List.replicate count .one) (.mark :: left) (.one :: .mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 : steps machine ⟨.running 31, fromLeft (.mark :: left) (List.replicate count .one ++ .one :: .mark :: rest)⟩ 1 =
      ⟨.halted .accept, RemoteAdd.inputTape (count + 1) middle index word spare left right⟩ := by
    have hh : steps machine ⟨.running 31, fromLeft (.mark :: left) (List.replicate count .one ++ .one :: .mark :: rest)⟩ 1 =
        ⟨.halted .accept, fromRight left (.mark :: (List.replicate count .one ++ .one :: .mark :: rest))⟩ := rfl
    simpa [RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, rest, List.replicate_succ', List.append_assoc] using hh
  have ht := chain (chain (chain (j := 1) h0 (k := 1) h1) h2) h3
  simpa [fields, FieldHoleShift.word, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, rest, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

def runtime (count middle index written : Nat) : Nat := 2 * count + 4 * middle + 4 * index + 4 * written + 18

theorem run (count middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count middle index word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape count middle index word (spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (count + 1) middle index word spare left right⟩ := by
  have ht := FieldHoleShift.run (fields middle index word) (List.replicate count .one ++ .mark :: left)
    (List.replicate spare .blank ++ right) rfl (fields_clean middle index word)
  obtain ⟨a, ha, hu⟩ := Subroutine.bounded_run (FieldHoleShift.machine 3) machine embed resume embedded_transition _ _ _ .accept ht
  refine ⟨count + middle + index + word.length + 5 + a + (count + 3), ?_, ?_⟩
  · simp only [fields, FieldHoleShift.word, List.length_append, List.length_reverse, List.length_map,
      List.length_cons, List.length_nil, List.length_replicate] at ha
    simp only [runtime]
    omega
  · exact chain (chain (enter count middle index word spare left right) hu)
      (by simpa only [List.append_assoc] using leave count middle index word spare left right)

end PNP.TM.RemoteOuterIncrement
