import PNP.TM.UnaryLength
import PNP.TM.BinaryCounter

/-! Locate the highest one in a padded little-endian assignment, count its
payload in an exterior unary register, and restore the assignment. All
operations are finite tape machines; the all-zero assignment rejects.
The initial exterior to the left is blank for the register allocation. -/
namespace PNP.TM.AssignmentLength

open SegmentScan BinaryCounter

def markMachine : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .one => ⟨.running 3, .mark, .left⟩
    | 2, .mark => ⟨.halted .reject, .mark, .stay⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def padded (payload : List Bool) (padding : Nat) : List Bool :=
  payload ++ true :: List.replicate padding false

def afterSentinel (padding : Nat) (tail : List Symbol) : List Symbol :=
  List.replicate padding .zero ++ .mark :: tail

def markedTape (payload : List Bool) (padding : Nat) (older tail : List Symbol) : Tape :=
  fromRight (.mark :: older) (payload.map bitToSymbol ++ .mark :: afterSentinel padding tail)

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem mark_run (payload : List Bool) (padding : Nat) (older tail : List Symbol) :
    steps markMachine ⟨.running markMachine.start, layout (padded payload padding) older tail⟩
      (2 * (payload.length + padding + 1) + 3) =
      ⟨.halted .accept, markedTape payload padding older tail⟩ := by
  let word := (padded payload padding).map bitToSymbol
  let zeros := List.replicate padding Symbol.zero
  let back := (payload.map bitToSymbol).reverse ++ .mark :: older
  have h0 := step_right markMachine 0 .mark .mark (.running 1) older (word ++ .mark :: tail) rfl
  have h1 := scan_right markMachine 1 id word (.mark :: older) (.mark :: tail) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id] at h1
  have h2 := step_left markMachine 1 .mark .mark (.running 2) (word.reverse ++ .mark :: older) tail rfl
  have h3 := scan_left markMachine 2 id zeros (.one :: back) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, zeros] at h3
  have h4 := step_fromLeft markMachine 2 .one .mark (.running 3) back (afterSentinel padding tail) rfl
  have h5 := scan_left markMachine 3 id (payload.map bitToSymbol).reverse (.mark :: older)
    (.mark :: afterSentinel padding tail) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h5
  have h6 := step_right markMachine 3 .mark .mark (.halted .accept) older
    (payload.map bitToSymbol ++ .mark :: afterSentinel padding tail) rfl
  have he : word.reverse ++ .mark :: older = zeros ++ .one :: back := by
    simp [word, padded, zeros, back, List.reverse_append, bitToSymbol, List.append_assoc]
  rw [he] at h1 h2
  have h := chain (chain (chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3)
    (j := 1) h4) h5) (j := 1) h6
  have ht : 1 + word.length + 1 + padding + 1 + payload.length + 1 =
      2 * (payload.length + padding + 1) + 3 := by simp [word, padded]; omega
  rwa [ht] at h

theorem mark_zero (width : Nat) (older tail : List Symbol) :
    steps markMachine ⟨.running markMachine.start, layout (List.replicate width false) older tail⟩
      (2 * width + 3) =
      ⟨.halted .reject, layout (List.replicate width false) older tail⟩ := by
  let zeros := List.replicate width Symbol.zero
  have h0 := step_right markMachine 0 .mark .mark (.running 1) older (zeros ++ .mark :: tail) rfl
  have h1 := scan_right markMachine 1 id zeros (.mark :: older) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, zeros] at h1
  have h2 := step_left markMachine 1 .mark .mark (.running 2) (zeros ++ .mark :: older) tail rfl
  have h3 := scan_left markMachine 2 id zeros (.mark :: older) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, zeros] at h3
  have h4 : steps markMachine ⟨.running 2, fromLeft (.mark :: older) (zeros ++ .mark :: tail)⟩ 1 =
      ⟨.halted .reject, layout (List.replicate width false) older tail⟩ := by
    simp only [layout, List.map_replicate, bitToSymbol]; rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  rw [show 1 + width + 1 + width + 1 = 2 * width + 3 by omega] at h
  simpa only [layout, List.map_replicate, bitToSymbol] using h

def restoreMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .mark => ⟨.running 1, .one, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem restore_run (payload : List Bool) (padding : Nat) (older tail : List Symbol) :
    steps restoreMachine ⟨.running restoreMachine.start, markedTape payload padding older tail⟩
      (2 * payload.length + 2) =
      ⟨.halted .accept, layout (padded payload padding) older tail⟩ := by
  have h0 := scan_right restoreMachine 0 id (payload.map bitToSymbol) (.mark :: older)
    (.mark :: afterSentinel padding tail) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h0
  have h1 := step_left restoreMachine 0 .mark .one (.running 1)
    ((payload.map bitToSymbol).reverse ++ .mark :: older) (afterSentinel padding tail) rfl
  have h2 := scan_left restoreMachine 1 id (payload.map bitToSymbol).reverse (.mark :: older)
    (.one :: afterSentinel padding tail) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h2
  have h3 : steps restoreMachine
      ⟨.running 1, fromLeft (.mark :: older) (payload.map bitToSymbol ++ .one :: afterSentinel padding tail)⟩ 1 =
      ⟨.halted .accept, layout (padded payload padding) older tail⟩ := by
    simp only [layout, padded, List.map_append, List.map_cons, List.map_replicate,
      bitToSymbol, List.append_assoc, List.cons_append, afterSentinel]; rfl
  have h := chain (chain (chain h0 (j := 1) h1) h2) h3
  rwa [show payload.length + 1 + payload.length + 1 = 2 * payload.length + 2 by omega] at h

def seedMachine : TM 10 := seq markMachine (UnaryLength.seed false)
def countMachine : TM 25 := seq seedMachine UnaryLength.machine
def machine : TM 27 := seq countMachine restoreMachine

def outputTape (payload : List Bool) (padding : Nat) (tail : List Symbol) : Tape :=
  layout (padded payload padding) (RetainedStart.stateFrame payload.length) tail

def time (width payloadLength : Nat) : Nat :=
  2 * width + payloadLength * (2 * payloadLength + 7) + 3 * payloadLength + 12

theorem run_positive (payload : List Bool) (padding : Nat) (tail : List Symbol) :
    ∃ t, t ≤ time (payload.length + padding + 1) payload.length ∧
      steps machine ⟨.running machine.start, layout (padded payload padding) [] tail⟩ t =
        ⟨.halted .accept, outputTape payload padding tail⟩ := by
  have hs := UnaryLength.seed_run false (payload.map bitToSymbol ++ .mark :: afterSentinel padding tail)
  obtain ⟨i, hi, hr⟩ := seq_bounded_runs markMachine (UnaryLength.seed false) _ _ _
    (2 * (payload.length + padding + 1) + 3) 4 .accept (mark_run payload padding [] tail) hs
  obtain ⟨j, hj, hc⟩ := UnaryLength.run payload [] 0 (afterSentinel padding tail)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hj hc
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs seedMachine UnaryLength.machine _ _ _ i j .accept hr hc
  have hf := restore_run payload padding (RetainedStart.stateFrame payload.length) tail
  obtain ⟨l, hl, he⟩ := seq_bounded_runs countMachine restoreMachine _ _ _ k (2 * payload.length + 2) .accept ht hf
  refine ⟨l, ?_, he⟩
  simp only [time, UnaryLength.time, Nat.mul_zero, Nat.zero_add] at *
  omega

theorem run_zero (width : Nat) (tail : List Symbol) :
    ∃ t, t ≤ 2 * width + 3 ∧
      steps machine ⟨.running machine.start, layout (List.replicate width false) [] tail⟩ t =
        ⟨.halted .reject, layout (List.replicate width false) [] tail⟩ := by
  obtain ⟨i, hi, hr⟩ := seq_bounded_reject markMachine (UnaryLength.seed false) _ _ _ (mark_zero width [] tail)
  obtain ⟨j, hj, hs⟩ := seq_bounded_reject seedMachine UnaryLength.machine _ _ i hr
  obtain ⟨k, hk, ht⟩ := seq_bounded_reject countMachine restoreMachine _ _ j hs
  exact ⟨k, by omega, ht⟩

/-- Erase the temporary exterior length register, preserving the anchor and
all assignment/formula cells. The visited exterior remains explicitly blank
in the finite zipper, which is equivalent to the initial implicit blanks. -/
def clearMachine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.running 1, .blank, .left⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 2, .blank => ⟨.running 2, .blank, .right⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem clear_run (count : Nat) (data : List Symbol) :
    steps clearMachine ⟨.running clearMachine.start,
      fromRight (RetainedStart.stateFrame count) (.mark :: data)⟩ (2 * count + 3) =
      ⟨.halted .accept, fromRight (List.replicate (count + 1) .blank) (.mark :: data)⟩ := by
  have h0 := step_left clearMachine 0 .mark .mark (.running 1) (RetainedStart.stateFrame count) data rfl
  have h1 := scan_left clearMachine 1 (fun _ => .blank) (List.replicate count .one) [.mark] (.mark :: data)
    (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h1
  have h2 := step_right clearMachine 1 .mark .blank (.running 2) []
    (List.replicate count .blank ++ .mark :: data) rfl
  have h3 := scan_right clearMachine 2 id (List.replicate count .blank) [.blank] (.mark :: data)
    (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h3
  have h4 : steps clearMachine
      ⟨.running 2, fromRight (List.replicate count .blank ++ [.blank]) (.mark :: data)⟩ 1 =
      ⟨.halted .accept, fromRight (List.replicate (count + 1) .blank) (.mark :: data)⟩ := by
    rw [List.replicate_succ']; rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  rwa [show 1 + count + 1 + count + 1 = 2 * count + 3 by omega] at h

theorem cleared_equiv (count : Nat) (data : List Symbol) :
    Tape.TapeEquiv (fromRight (List.replicate count .blank) (.mark :: data))
      (fromRight [] (.mark :: data)) := by
  refine ⟨rfl, ?_, Tape.ListEquiv.refl _⟩
  intro i
  change Tape.getAt (List.replicate count .blank) i = .blank
  induction count generalizing i with
  | zero => rfl
  | succ count ih => cases i <;> simp [List.replicate_succ, Tape.getAt, ih]

end PNP.TM.AssignmentLength
