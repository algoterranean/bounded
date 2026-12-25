import PNP.TM.RemoteStateClear
import PNP.TM.Subroutine

/-! Reset or increment the exterior unary register from a binary master
cursor. Both operations restore that cursor. Reset closes the zero register
after erasing; increment moves its left mark into the blank exterior. -/

namespace PNP.TM.RemoteRegister

open PNP.Strings SegmentScan Tape

def seek (b : Bool) : Fin 11 := if b then 1 else 2
def count (b : Bool) : Fin 11 := if b then 3 else 4
def plant (b : Bool) : Fin 11 := if b then 5 else 6
def home (b : Bool) : Fin 11 := if b then 7 else 8
def restore (b : Bool) : Fin 11 := if b then 9 else 10

/-- False closes an open field; true increments an already closed field. -/
def extend (increment : Bool) : TM 11 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .blank, .left⟩
    | 0, .zero => ⟨.running 2, .blank, .left⟩
    | 1, .one | 1, .zero => ⟨.running 1, s, .left⟩
    | 2, .one | 2, .zero => ⟨.running 2, s, .left⟩
    | 1, .mark => ⟨.running 3, .mark, .left⟩
    | 2, .mark => ⟨.running 4, .mark, .left⟩
    | 3, .one => ⟨.running 3, .one, .left⟩
    | 4, .one => ⟨.running 4, .one, .left⟩
    | 3, .mark => if increment then ⟨.running 5, .one, .left⟩ else ⟨.halted .reject, s, .stay⟩
    | 4, .mark => if increment then ⟨.running 6, .one, .left⟩ else ⟨.halted .reject, s, .stay⟩
    | 3, .blank => if increment then ⟨.halted .reject, s, .stay⟩ else ⟨.running 7, .mark, .right⟩
    | 4, .blank => if increment then ⟨.halted .reject, s, .stay⟩ else ⟨.running 8, .mark, .right⟩
    | 5, .blank => ⟨.running 7, .mark, .right⟩
    | 6, .blank => ⟨.running 8, .mark, .right⟩
    | 7, .one => ⟨.running 7, .one, .right⟩
    | 8, .one => ⟨.running 8, .one, .right⟩
    | 7, .mark => ⟨.running 9, .mark, .right⟩
    | 8, .mark => ⟨.running 10, .mark, .right⟩
    | 9, .one | 9, .zero => ⟨.running 9, s, .right⟩
    | 10, .one | 10, .zero => ⟨.running 10, s, .right⟩
    | 9, .blank => ⟨.halted .accept, .one, .stay⟩
    | 10, .blank => ⟨.halted .accept, .zero, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def reset : TM 20 := seq RemoteStateClear.machine (extend false)
def increment : TM 11 := extend true
def cursor := RemoteStateClear.inputTape

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem enter (mode b : Bool) (before : BitString) (value : Nat) (older later : List Symbol) :
    steps (extend mode) ⟨.running 0, fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate value .one ++ older)) (bitToSymbol b :: later)⟩
      (before.length + value + 2) =
      ⟨.running (count b), fromLeft older (List.replicate value .one ++ .mark :: (before.map bitToSymbol ++ .blank :: later))⟩ := by
  have h0 := step_left (extend mode) 0 (bitToSymbol b) .blank (.running (seek b))
    ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate value .one ++ older)) later (by cases b <;> rfl)
  have h1 := scan_left (extend mode) (seek b) id (before.map bitToSymbol).reverse
    (.mark :: (List.replicate value .one ++ older)) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_fromLeft (extend mode) (seek b) .mark .mark (.running (count b))
    (List.replicate value .one ++ older) (before.map bitToSymbol ++ .blank :: later) (by cases b <;> rfl)
  have h3 := scan_left (extend mode) (count b) id (List.replicate value .one) older
    (.mark :: (before.map bitToSymbol ++ .blank :: later)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  simpa only [show 1 + before.length + 1 + value = before.length + value + 2 by omega] using
    chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3

theorem return_run (mode b : Bool) (before : BitString) (value : Nat) (later : List Symbol) :
    steps (extend mode) ⟨.running (home b), fromRight [.mark]
      (List.replicate value .one ++ .mark :: (before.map bitToSymbol ++ .blank :: later))⟩
      (value + before.length + 2) = ⟨.halted .accept, cursor before value (bitToSymbol b :: later)⟩ := by
  have h0 := scan_right (extend mode) (home b) id (List.replicate value .one) [.mark]
    (.mark :: (before.map bitToSymbol ++ .blank :: later)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_right (extend mode) (home b) .mark .mark (.running (restore b))
    (RetainedStart.stateFrame value) (before.map bitToSymbol ++ .blank :: later) (by cases b <;> rfl)
  have h2 := scan_right (extend mode) (restore b) id (before.map bitToSymbol)
    (.mark :: RetainedStart.stateFrame value) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.length_map] at h2
  have h3 : steps (extend mode) ⟨.running (restore b), fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame value) (.blank :: later)⟩ 1 =
      ⟨.halted .accept, cursor before value (bitToSymbol b :: later)⟩ := by cases b <;> rfl
  simpa only [show value + 1 + before.length + 1 = value + before.length + 2 by omega] using
    chain (chain (chain h0 (j := 1) h1) h2) h3

theorem close_run (before : BitString) (value : Nat) (b : Bool) (later : List Symbol) :
    steps (extend false) ⟨.running 0, RetainedStart.copyTape before value (bitToSymbol b :: later)⟩
      (2 * before.length + 2 * value + 5) =
      ⟨.halted .accept, cursor before value (bitToSymbol b :: later)⟩ := by
  have h0 := enter false b before value [] later
  have h1 := step_right (extend false) (count b) .blank .mark (.running (home b)) []
    (List.replicate value .one ++ .mark :: (before.map bitToSymbol ++ .blank :: later)) (by cases b <;> rfl)
  have ht := chain (chain h0 (j := 1) h1) (return_run false b before value later)
  simpa [RetainedStart.copyTape, show before.length + value + 2 + 1 + (value + before.length + 2) =
    2 * before.length + 2 * value + 5 by omega] using ht

theorem increment_run (before : BitString) (value : Nat) (b : Bool) (later : List Symbol) :
    steps increment ⟨.running increment.start, cursor before value (bitToSymbol b :: later)⟩
      (2 * before.length + 2 * value + 7) =
      ⟨.halted .accept, cursor before (value + 1) (bitToSymbol b :: later)⟩ := by
  have h0 := enter true b before value [.mark] later
  have h1 := step_fromLeft (extend true) (count b) .mark .one (.running (plant b)) []
    (List.replicate value .one ++ .mark :: (before.map bitToSymbol ++ .blank :: later)) (by cases b <;> rfl)
  have h2 := step_right (extend true) (plant b) .blank .mark (.running (home b)) []
    (.one :: (List.replicate value .one ++ .mark :: (before.map bitToSymbol ++ .blank :: later))) (by cases b <;> rfl)
  have ht := chain (chain (chain h0 (j := 1) h1) (j := 1) h2)
    (by simpa only [List.replicate_succ, List.cons_append] using return_run true b before (value + 1) later)
  simpa only [increment, extend, cursor, RemoteStateClear.inputTape, RetainedStart.stateFrame,
    show before.length + value + 2 + 1 + 1 + (value + 1 + before.length + 2) =
      2 * before.length + 2 * value + 7 by omega] using ht

theorem reset_run (before : BitString) (old : Nat) (b : Bool) (later : List Symbol) :
    ∃ k, k ≤ 4 * before.length + 2 * old + 10 ∧
      (steps reset ⟨.running reset.start, cursor before old (bitToSymbol b :: later)⟩ k).state = .halted .accept ∧
      TapeEquiv (steps reset ⟨.running reset.start, cursor before old (bitToSymbol b :: later)⟩ k).tape
        (cursor before 0 (bitToSymbol b :: later)) := by
  have h0 := RemoteStateClear.clear_exact before old b later
  have he := steps_TapeEquiv (extend false) (.running 0)
    (RemoteStateClear.output_equiv before old (bitToSymbol b :: later)) (2 * before.length + 5)
  have h1 := close_run before 0 b later
  simp only [Nat.mul_zero, Nat.add_zero] at h1
  rw [h1] at he
  let c := steps (extend false) ⟨.running 0, RemoteStateClear.outputTape before old (bitToSymbol b :: later)⟩
    (2 * before.length + 5)
  have hc : c = ⟨.halted .accept, c.tape⟩ := by
    have hs : c.state = .halted .accept := he.1
    rw [← hs]
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs RemoteStateClear.machine (extend false) _ _ _
    (2 * before.length + 2 * old + 5) (2 * before.length + 5) .accept h0 hc
  change steps reset ⟨.running reset.start, cursor before old (bitToSymbol b :: later)⟩ k = _ at ht
  exact ⟨k, by omega, congrArg Config.state ht, by simpa only [ht] using he.2⟩

theorem reset_equiv (before : BitString) (old : Nat) (b : Bool) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (cursor before old (bitToSymbol b :: later))) :
    ∃ k, k ≤ 4 * before.length + 2 * old + 10 ∧
      (steps reset ⟨.running reset.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps reset ⟨.running reset.start, input⟩ k).tape (cursor before 0 (bitToSymbol b :: later)) := by
  obtain ⟨k, hk, hs, ht⟩ := reset_run before old b later
  have he := steps_TapeEquiv reset (.running reset.start) hp k
  exact ⟨k, hk, he.1.trans hs, he.2.trans ht⟩

theorem increment_equiv (before : BitString) (value : Nat) (b : Bool) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (cursor before value (bitToSymbol b :: later))) :
    (steps increment ⟨.running increment.start, input⟩ (2 * before.length + 2 * value + 7)).state = .halted .accept ∧
      TapeEquiv (steps increment ⟨.running increment.start, input⟩ (2 * before.length + 2 * value + 7)).tape
        (cursor before (value + 1) (bitToSymbol b :: later)) := by
  have he := steps_TapeEquiv increment (.running increment.start) hp (2 * before.length + 2 * value + 7)
  rw [increment_run] at he
  exact he

end PNP.TM.RemoteRegister
