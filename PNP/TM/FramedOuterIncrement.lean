import PNP.TM.FieldHoleShift
import PNP.TM.FramedFor
import PNP.TM.Subroutine

/-! Increment the outer of two unary registers, preserving the inner register
and binary output. The fixed 25-state machine uses the existing two-field
hole shifter. Both registers are tape data; no state count depends on them. -/

namespace PNP.TM.FramedOuterIncrement

open PNP.Strings SegmentScan FramedOutput

def fields (index : Nat) (word : BitString) : List (List Symbol) :=
  [(word.map bitToSymbol).reverse, List.replicate index .one]

theorem fields_clean (index : Nat) (word : BitString) : FixedFrameScan.Clean (fields index word) := by
  intro field hf s hs
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide

def embed (q : Fin 18) : Fin 25 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 25
  | .accept => .running 22
  | .reject => .halted .reject

def machine : TM 25 where
  start := 18
  transition := fun q s =>
    if h : q.val < 18 then
      let tr := (FieldHoleShift.machine 2).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 18, .mark => ⟨.running 19, .mark, .right⟩
    | 19, .one => ⟨.running 19, .one, .right⟩
    | 19, .mark => ⟨.running 20, .mark, .right⟩
    | 20, .one => ⟨.running 20, .one, .right⟩
    | 20, .mark => ⟨.running 21, .mark, .right⟩
    | 21, .zero | 21, .one => ⟨.running 21, s, .right⟩
    | 21, .blank => ⟨.running (embed (FieldHoleShift.machine 2).start), .blank, .stay⟩
    | 22, .mark => ⟨.running 23, .mark, .left⟩
    | 23, .blank => ⟨.running 24, .one, .left⟩
    | 24, .one => ⟨.running 24, .one, .left⟩
    | 24, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 18) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume ((FieldHoleShift.machine 2).transition q s).nextState,
        ((FieldHoleShift.machine 2).transition q s).write, ((FieldHoleShift.machine 2).transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start, FramedFor.inputTape count index word (spare + 1) left right⟩
      (count + index + word.length + 4) =
      ⟨.running (embed (FieldHoleShift.machine 2).start),
        fromRight (FieldHoleShift.word (fields index word) ++ (List.replicate count .one ++ .mark :: left))
          (.blank :: (List.replicate spare .blank ++ right))⟩ := by
  let rest := word.map bitToSymbol ++ .blank :: (List.replicate spare .blank ++ right)
  have h0 := step_right machine 18 .mark .mark (.running 19) left
    (List.replicate count .one ++ .mark :: (List.replicate index .one ++ .mark :: rest)) rfl
  have h1 := scan_right machine 19 id (List.replicate count .one) (.mark :: left)
    (.mark :: (List.replicate index .one ++ .mark :: rest)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_right machine 19 .mark .mark (.running 20) (List.replicate count .one ++ .mark :: left)
    (List.replicate index .one ++ .mark :: rest) rfl
  have h3 := scan_right machine 20 id (List.replicate index .one) (.mark :: (List.replicate count .one ++ .mark :: left))
    (.mark :: rest) (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 := step_right machine 20 .mark .mark (.running 21)
    (List.replicate index .one ++ .mark :: (List.replicate count .one ++ .mark :: left)) rest rfl
  have h5 := scan_bits_right machine 21 word
    (.mark :: (List.replicate index .one ++ .mark :: (List.replicate count .one ++ .mark :: left)))
    (.blank :: (List.replicate spare .blank ++ right)) (by intro b; cases b <;> rfl)
  have h6 : steps machine ⟨.running 21,
      fromRight ((word.map bitToSymbol).reverse ++ .mark :: (List.replicate index .one ++ .mark :: (List.replicate count .one ++ .mark :: left)))
        (.blank :: (List.replicate spare .blank ++ right))⟩ 1 =
      ⟨.running (embed (FieldHoleShift.machine 2).start),
        fromRight ((word.map bitToSymbol).reverse ++ .mark :: (List.replicate index .one ++ .mark :: (List.replicate count .one ++ .mark :: left)))
          (.blank :: (List.replicate spare .blank ++ right))⟩ := rfl
  have ht := chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) h6
  simpa [FramedFor.inputTape, fields, FieldHoleShift.word, rest, List.append_assoc,
    List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem leave (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running 22,
      fromRight (.blank :: (List.replicate count .one ++ .mark :: left))
        ((FieldHoleShift.word (fields index word)).reverse ++ List.replicate spare .blank ++ right)⟩ (count + 3) =
      ⟨.halted .accept, FramedFor.inputTape (count + 1) index word spare left right⟩ := by
  let rest := List.replicate index Symbol.one ++ .mark :: (word.map bitToSymbol ++ List.replicate spare .blank ++ right)
  have h0 := step_left machine 22 .mark .mark (.running 23) (.blank :: (List.replicate count .one ++ .mark :: left)) rest rfl
  have h1 := step_fromLeft machine 23 .blank .one (.running 24) (List.replicate count .one ++ .mark :: left) (.mark :: rest) rfl
  have h2 := scan_left machine 24 id (List.replicate count .one) (.mark :: left) (.one :: .mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 : steps machine ⟨.running 24, fromLeft (.mark :: left) (List.replicate count .one ++ .one :: .mark :: rest)⟩ 1 =
      ⟨.halted .accept, FramedFor.inputTape (count + 1) index word spare left right⟩ := by
    have hh : steps machine ⟨.running 24, fromLeft (.mark :: left) (List.replicate count .one ++ .one :: .mark :: rest)⟩ 1 =
        ⟨.halted .accept, fromRight left (.mark :: (List.replicate count .one ++ .one :: .mark :: rest))⟩ := rfl
    simpa [FramedFor.inputTape, rest, List.replicate_succ', List.append_assoc] using hh
  have ht := chain (chain (chain (j := 1) h0 (k := 1) h1) h2) h3
  simpa [fields, FieldHoleShift.word, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, rest, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

def runtime (count index written : Nat) : Nat := 2 * count + 4 * index + 4 * written + 14

theorem run (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape count index word (spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape (count + 1) index word spare left right⟩ := by
  have ht := FieldHoleShift.run (fields index word) (List.replicate count .one ++ .mark :: left)
    (List.replicate spare .blank ++ right) rfl (fields_clean index word)
  obtain ⟨a, ha, hu⟩ := Subroutine.bounded_run (FieldHoleShift.machine 2) machine embed resume embedded_transition _ _ _ .accept ht
  refine ⟨count + index + word.length + 4 + a + (count + 3), ?_, ?_⟩
  · simp only [fields, FieldHoleShift.word, List.length_append, List.length_reverse, List.length_map,
      List.length_cons, List.length_nil, List.length_replicate] at ha
    simp only [runtime]
    omega
  · exact chain (chain (enter count index word spare left right) hu)
      (by simpa only [List.append_assoc] using leave count index word spare left right)

end PNP.TM.FramedOuterIncrement
