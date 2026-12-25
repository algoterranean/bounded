import PNP.TM.RemoteRegister

/-! Count a marked binary field in an exterior unary register, preserving
all source bits. The head returns to the beginning of the source field. -/
namespace PNP.TM.UnaryLength
open PNP.Strings SegmentScan

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def seed (one : Bool) : TM 6 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .blank => if one then ⟨.running 3, .one, .left⟩ else ⟨.running 5, .mark, .right⟩
    | 3, .blank => ⟨.running 4, .mark, .right⟩
    | 4, .one => ⟨.running 5, .one, .right⟩
    | 5, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def embed (q : Fin 11) : Fin 13 := ⟨q.val + 1, by omega⟩
def resume : HaltState → MachineState 13
  | .accept => .running 12
  | .reject => .halted .reject

def loop : TM 13 where
  start := 0
  transition := fun q s =>
    if h : q.val = 0 then match s with
      | .zero | .one => ⟨.running (embed RemoteRegister.increment.start), s, .stay⟩
      | .mark => ⟨.halted .accept, s, .stay⟩
      | .blank => ⟨.halted .reject, s, .stay⟩
    else if h' : q.val < 12 then
      let tr := RemoteRegister.increment.transition ⟨q.val - 1, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match s with
      | .zero | .one => ⟨.running 0, s, .right⟩
      | _ => ⟨.halted .reject, s, .stay⟩

def rewind : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def machine : TM 15 := seq loop rewind

theorem seed_run (one : Bool) (right : List Symbol) :
    steps (seed one) ⟨.running 0, fromRight [.mark] right⟩ (if one then 6 else 4) =
      ⟨.halted .accept, RemoteRegister.cursor [] (if one then 1 else 0) right⟩ := by
  cases one <;> cases right <;> rfl

theorem increment_transition (q : Fin 11) (s : Symbol) : loop.transition (embed q) s =
    ⟨Subroutine.mapState embed resume (RemoteRegister.increment.transition q s).nextState,
      (RemoteRegister.increment.transition q s).write, (RemoteRegister.increment.transition q s).move⟩ := by
  simp [loop, embed, show q.val + 1 < 12 by omega]

theorem one_run (before : BitString) (value : Nat) (b : Bool) (later : List Symbol) :
    ∃ k, k ≤ 2 * before.length + 2 * value + 9 ∧
      steps loop ⟨.running 0, RemoteRegister.cursor before value (bitToSymbol b :: later)⟩ k =
        ⟨.running 0, RemoteRegister.cursor (before ++ [b]) (value + 1) later⟩ := by
  have h0 : steps loop ⟨.running 0, RemoteRegister.cursor before value (bitToSymbol b :: later)⟩ 1 =
      ⟨.running (embed RemoteRegister.increment.start), RemoteRegister.cursor before value (bitToSymbol b :: later)⟩ := by
    cases b <;> rfl
  obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run RemoteRegister.increment loop embed resume
    increment_transition _ _ _ .accept (RemoteRegister.increment_run before value b later)
  have h1 := step_right loop 12 (bitToSymbol b) (bitToSymbol b) (.running 0)
    ((before.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame (value + 1)) later (by cases b <;> rfl)
  refine ⟨1 + k + 1, by omega, ?_⟩
  rw [steps_add, steps_add, h0, ht]
  simpa only [RemoteRegister.cursor, RemoteStateClear.inputTape, List.map_append, List.map_cons,
    List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using h1

def time (before value count : Nat) : Nat := count * (2 * before + 2 * value + 2 * count + 7) + 1

theorem loop_run (word before : BitString) (value : Nat) (later : List Symbol) :
    ∃ k, k ≤ time before.length value word.length ∧
      steps loop ⟨.running 0, RemoteRegister.cursor before value (word.map bitToSymbol ++ .mark :: later)⟩ k =
        ⟨.halted .accept, RemoteRegister.cursor (before ++ word) (value + word.length) (.mark :: later)⟩ := by
  induction word generalizing before value with
  | nil =>
    refine ⟨1, by simp [time], ?_⟩
    simp only [List.map_nil, List.nil_append, List.append_nil, List.length_nil, Nat.add_zero]
    rfl
  | cons b word ih =>
    obtain ⟨a, ha, ht⟩ := one_run before value b (word.map bitToSymbol ++ .mark :: later)
    obtain ⟨k, hk, hu⟩ := ih (before ++ [b]) (value + 1)
    refine ⟨a + k, ?_, ?_⟩
    · simp only [time, List.length_append, List.length_cons, List.length_nil,
        Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ha hk ⊢
      omega
    · simp only [List.map_cons, List.cons_append]
      rw [steps_add, ht, hu]
      simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem rewind_run (word : BitString) (value : Nat) (later : List Symbol) :
    steps rewind ⟨.running 0, RemoteRegister.cursor word value (.mark :: later)⟩ (word.length + 2) =
      ⟨.halted .accept, RemoteRegister.cursor [] value (word.map bitToSymbol ++ .mark :: later)⟩ := by
  have h0 := step_left rewind 0 .mark .mark (.running 1)
    ((word.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame value) later rfl
  have h1 := scan_left rewind 1 id (word.map bitToSymbol).reverse (.mark :: RetainedStart.stateFrame value)
    (.mark :: later) (by intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_right rewind 1 .mark .mark (.halted .accept) (RetainedStart.stateFrame value)
    (word.map bitToSymbol ++ .mark :: later) rfl
  have ht := chain (chain (i := 1) h0 h1) (j := 1) h2
  simpa only [show 1 + word.length + 1 = word.length + 2 by omega] using ht

theorem run (word before : BitString) (value : Nat) (later : List Symbol) :
    ∃ k, k ≤ time before.length value word.length + before.length + word.length + 2 ∧
      steps machine ⟨.running machine.start, RemoteRegister.cursor before value (word.map bitToSymbol ++ .mark :: later)⟩ k =
        ⟨.halted .accept, RemoteRegister.cursor [] (value + word.length)
          ((before ++ word).map bitToSymbol ++ .mark :: later)⟩ := by
  obtain ⟨a, ha, ht⟩ := loop_run word before value later
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs loop rewind _ _ _ a ((before ++ word).length + 2) .accept ht
    (rewind_run (before ++ word) (value + word.length) later)
  exact ⟨k, by simp only [List.length_append] at hk; omega, hu⟩

end PNP.TM.UnaryLength
