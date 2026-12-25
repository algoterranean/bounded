import PNP.TM.FramedFor

/-! Copy an outer unary register through an unchanged inner unary register
to the binary output. The ten-state machine is the proved physical loop with
a five-state bit-writing body and zero register stride. Two-state navigation
routines move between the outer and inner register anchors. -/

namespace PNP.TM.RemoteUnaryAppend

open PNP.Strings SegmentScan FramedOutput

def innerFrame (count : Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate count .one ++ .mark :: leftFrame

def inward : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def outward : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem inward_run (count index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps inward ⟨.running inward.start, FramedFor.inputTape count index word capacity leftFrame rightFrame⟩
      (count + 2) = ⟨.halted .accept, layout index word capacity (innerFrame count leftFrame) rightFrame⟩ := by
  let tail := .mark :: (List.replicate index Symbol.one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ rightFrame))
  have hstart := step_right inward 0 .mark .mark (.running 1) leftFrame (List.replicate count .one ++ tail) rfl
  have hscan := scan_right inward 1 id (List.replicate count .one) (.mark :: leftFrame) tail (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at hscan
  have hhalt : steps inward ⟨.running 1, layout index word capacity (innerFrame count leftFrame) rightFrame⟩ 1 =
      ⟨.halted .accept, layout index word capacity (innerFrame count leftFrame) rightFrame⟩ := rfl
  have ht := chain (chain (j := 1) hstart hscan) hhalt
  have htime : 1 + count + 1 = count + 2 := by omega
  rw [htime] at ht
  exact ht

theorem outward_run (count index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps outward ⟨.running outward.start, layout index word capacity (innerFrame count leftFrame) rightFrame⟩
      (count + 2) = ⟨.halted .accept, FramedFor.inputTape count index word capacity leftFrame rightFrame⟩ := by
  let tail := List.replicate index Symbol.one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ rightFrame)
  have hstart := step_left outward 0 .mark .mark (.running 1) (innerFrame count leftFrame) tail rfl
  have hscan := scan_left outward 1 id (List.replicate count .one) (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at hscan
  have hhalt : steps outward
      ⟨.running 1, fromLeft (.mark :: leftFrame) (List.replicate count .one ++ .mark :: tail)⟩ 1 =
      ⟨.halted .accept, FramedFor.inputTape count index word capacity leftFrame rightFrame⟩ := rfl
  have ht := chain (chain (j := 1) hstart hscan) hhalt
  have htime : 1 + count + 1 = count + 2 := by omega
  rw [htime] at ht
  exact ht

def body : FramedFor.Body 5 where
  machine := FramedOutput.bit true
  emit := fun _ => [true]
  stride := 0
  runtime := fun index written => 2 * index + 2 * written + 5
  runtime_mono := by intro i j a b hi ha; omega
  run := by
    intro index word spare leftFrame rightFrame
    refine ⟨2 * index + 2 * word.length + 5, Nat.le_refl _, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      bit_run true index word (spare + 1) leftFrame rightFrame

def machine : TM 10 := FramedFor.machine body

theorem output_eq (index count : Nat) : FramedFor.output body index count = List.replicate count true := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change true :: FramedFor.output body index count = _
      rw [ih, List.replicate_succ]

theorem space_eq (index count : Nat) : FramedFor.space body index count = count := by
  rw [FramedFor.space, output_eq]
  simp [body]

theorem iterationBound_eq (index count written : Nat) :
    FramedFor.iterationBound body index count written = 2 * index + 2 * written + 4 * count + 9 := by
  rw [FramedFor.iterationBound, output_eq]
  simp only [body, Nat.mul_zero, Nat.add_zero, List.length_replicate, Nat.mul_add]
  omega

theorem run (count index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ count * (2 * index + 2 * word.length + 4 * count + 9) + 2 ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count index word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout index (word ++ List.replicate count true) (spare + 1)
          (innerFrame count leftFrame) rightFrame⟩ := by
  have hr := FramedFor.run body count index word spare leftFrame rightFrame
  simpa only [space_eq, output_eq, iterationBound_eq, show body.stride = 0 from rfl,
    Nat.mul_zero, Nat.add_zero] using hr

end PNP.TM.RemoteUnaryAppend
