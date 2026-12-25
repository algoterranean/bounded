import PNP.TM.RetainedStart
import PNP.TM.StateBound

/-! Copy the complete raw input after retaining its start-state header.
The new unary field lies beyond the master source and survives any later
routine that preserves the supplied older frame. -/

namespace PNP.TM.StartBackup

open PNP.Strings SegmentScan

/-- Close a binary word whose left boundary has already been installed. -/
def closeMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .blank => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem close_exact (input : BitString) (older : List Symbol) :
    steps closeMachine ⟨.running closeMachine.start, fromRight (.mark :: older) (input.map bitToSymbol)⟩
      (2 * input.length + 2) =
      ⟨.halted .accept, ReserveCopySpace.inputTape input [] older⟩ := by
  have hs := scan_right closeMachine 0 id (input.map bitToSymbol) (.mark :: older) [] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.append_nil, List.map_id, List.length_map] at hs
  have he := step_left closeMachine 0 .blank .mark (.running 1)
    ((input.map bitToSymbol).reverse ++ .mark :: older) [] rfl
  have hb := scan_left closeMachine 1 id (input.map bitToSymbol).reverse (.mark :: older) [.mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at hb
  have hh := step_right closeMachine 1 .mark .mark (.halted .accept) older (input.map bitToSymbol ++ [.mark]) rfl
  have htime : 2 * input.length + 2 = input.length + 1 + input.length + 1 := by omega
  rw [htime]
  exact chain (chain (chain hs (k := 1) he) hb) (k := 1) hh

def copyMachine : TM 38 := seq closeMachine ReserveCopySpace.copyMachine
def machine : TM 49 := seq RetainedStart.machine copyMachine

def sourceFrame (input : BitString) (start : Nat) : List Symbol :=
  (input.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame start

def outputTape (input : BitString) (start : Nat) : Tape :=
  StateBound.inputTape input (sourceFrame input start)

theorem copy_run (input : BitString) (start : Nat) :
    ∃ k, k ≤ 4 * input.length * input.length + 16 * input.length + 12 ∧
      steps copyMachine ⟨.running copyMachine.start, RetainedStart.outputTape input start⟩ k =
        ⟨.halted .accept, outputTape input start⟩ := by
  obtain ⟨j, hj, ht⟩ := ReserveCopySpace.reserve_copy_run input [] (RetainedStart.stateFrame start)
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs closeMachine ReserveCopySpace.copyMachine _ _ _
    (2 * input.length + 2) j .accept (close_exact input (RetainedStart.stateFrame start)) ht
  refine ⟨k, ?_, ?_⟩
  · simp only [ReserveCopySpace.reserveTime, List.length_nil, Nat.add_zero,
      Nat.mul_add, Nat.mul_comm] at hj ⊢
    simp only [← Nat.mul_assoc] at hj ⊢
    omega
  · simpa [RetainedStart.outputTape, outputTape, sourceFrame, StateBound.inputTape,
      BinaryCopy.copiedTape] using hu

def resultTape (input : BitString) : Tape :=
  match RetainedStart.parse input with
  | none => RetainedStart.resultTape input
  | some start => outputTape input start

theorem retained_success (input : BitString) (start : Nat)
    (hp : RetainedStart.parse input = some start) :
    RetainedStart.resultTape input = RetainedStart.outputTape input start := by
  obtain ⟨⟨n, rest⟩, hn, ht⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨q, suffix⟩, hq, he⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj he
  simp only [RetainedStart.resultTape, hn, hq]

/-- Both copies and the unary start survive success; missing headers reject. -/
theorem run (input : BitString) :
    ∃ k, k ≤ 16 * (input.length + 2) * (input.length + 2) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (RetainedStart.parse input).isSome then .accept else .reject), resultTape input⟩ := by
  obtain ⟨i, hi, ht⟩ := RetainedStart.run input
  cases hp : RetainedStart.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject RetainedStart.machine copyMachine _ _ i ht
    refine ⟨k, ?_, by simpa only [resultTape, hp] using hu⟩
    simp only [Nat.mul_assoc] at hi ⊢; omega
  | some start =>
    simp only [hp, Option.isSome_some, ↓reduceIte, retained_success input start hp] at ht
    obtain ⟨j, hj, hu⟩ := copy_run input start
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs RetainedStart.machine copyMachine _ _ _ i j .accept ht hu
    refine ⟨k, ?_, by simpa only [resultTape, hp] using hv⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm] at hi hj ⊢
    simp only [← Nat.mul_assoc] at hi hj ⊢
    omega

theorem parsed_run (input : BitString) (start : Nat) (hp : RetainedStart.parse input = some start) :
    ∃ k, k ≤ 16 * (input.length + 2) * (input.length + 2) ∧
      steps machine (initConfig machine input) k = ⟨.halted .accept, outputTape input start⟩ := by
  obtain ⟨k, hk, ht⟩ := run input
  exact ⟨k, hk, by simpa only [hp, Option.isSome_some, ↓reduceIte, resultTape] using ht⟩

end PNP.TM.StartBackup
