import PNP.TM.FixedFrameScan
import PNP.TM.FrameRoutes
import PNP.TM.RegisteredWindow
import PNP.TM.StartBackup
import PNP.TM.OuterCounter

/-!
Visit the protected binary master from the replay anchor and return after
an arbitrary change to its exterior state. Three interior bound cells hold
the temporary return address. The five intervening replay fields may be
empty; the replay data and exterior state may contain arbitrary symbols.
-/

namespace PNP.TM.MasterRoute

open PNP.Strings SegmentScan

def fields (spare index clock : Nat) (bits : BitString) : List (List Symbol) :=
  [List.replicate index .one, List.replicate spare .zero, List.replicate clock .one,
    List.replicate bits.length .blank, (bits.map bitToSymbol).reverse]

def path (spare index clock : Nat) (bits : BitString) : List Symbol :=
  FixedFrameScan.word (fields spare index clock bits)

def middle (word : List Symbol) : List Symbol := .mark :: (word ++ [.one])

def description (bound gap used : Nat) (word older : List Symbol) : List Symbol :=
  List.replicate gap .blank ++ List.replicate bound .one ++
    middle word ++ TripleMark.delimiter ++ OuterCounter.frame used 0 older

def inputTape (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) : Tape :=
  fromLeft (path spare index clock bits ++ .mark ::
    description bound gap used word ((master.map bitToSymbol).reverse ++ .mark :: state)) data

def tail (spare index clock bound gap : Nat) (bits : BitString) (data : List Symbol) : List Symbol :=
  List.replicate (bound - 5) .one ++ List.replicate gap .blank ++
    .mark :: (path spare index clock bits).reverse ++ data

def continuation (spare index clock bound gap used : Nat) (bits : BitString)
    (word data : List Symbol) : List Symbol :=
  List.replicate (used + 1) .zero ++ TripleMark.delimiter ++
    (.one :: middle word).reverse ++ TripleMark.delimiter ++
      .one :: tail spare index clock bound gap bits data

def masterTape (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) : Tape :=
  fromRight (.mark :: state) (master.map bitToSymbol ++ .mark ::
    continuation spare index clock bound gap used bits word data)

theorem fields_clean (spare index clock : Nat) (bits : BitString) :
    FixedFrameScan.Clean (fields spare index clock bits) := by
  intro field hf s hs
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  all_goals try { obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide }
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  cases b <;> decide

theorem path_length (spare index clock : Nat) (bits : BitString) :
    (path spare index clock bits).length = spare + index + clock + 2 * bits.length + 5 := by
  simp [path, fields, FixedFrameScan.word]; omega

def enterBound : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one | 1, .blank => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def leaveBound : TM 1 where
  start := 0
  transition := fun _ s => if s = .mark then ⟨.halted .accept, s, .stay⟩
    else ⟨.running 0, s, .right⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem enter_bound_exact (bound gap : Nat) (older rest : List Symbol) :
    steps enterBound ⟨.running 0, fromRight
      (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: older) (.mark :: rest)⟩
      (gap + bound + 2) = ⟨.halted .accept, fromRight (.mark :: older)
        (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: rest)⟩ := by
  have h0 := step_left enterBound 0 .mark .mark (.running 1)
    (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: older) rest rfl
  have h1 := scan_left enterBound 1 id (List.replicate gap .blank ++ List.replicate bound .one)
    (.mark :: older) (.mark :: rest) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  simp only [List.map_id, List.reverse_append, List.reverse_replicate] at h1
  have h2 := step_right enterBound 1 .mark .mark (.halted .accept) older
    ((List.replicate bound .one ++ List.replicate gap .blank) ++ .mark :: rest) rfl
  simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    chain (chain (j := 1) h0 h1) (k := 1) h2

theorem leave_bound_exact (bound gap : Nat) (older rest : List Symbol) :
    steps leaveBound ⟨.running 0, fromRight older
      (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: rest)⟩
      (bound + gap + 1) = ⟨.halted .accept, fromRight
        (List.replicate gap .blank ++ List.replicate bound .one ++ older) (.mark :: rest)⟩ := by
  have h0 := scan_right leaveBound 0 id (List.replicate bound .one ++ List.replicate gap .blank)
    older (.mark :: rest) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  simp only [List.map_id, List.reverse_append, List.reverse_replicate] at h0
  have h1 : steps leaveBound ⟨.running 0, fromRight
      ((List.replicate gap .blank ++ List.replicate bound .one) ++ older) (.mark :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight
      ((List.replicate gap .blank ++ List.replicate bound .one) ++ older) (.mark :: rest)⟩ := rfl
  simpa [List.append_assoc] using chain h0 h1

def toMaster : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero => ⟨.running 1, .zero, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def fromMaster : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .zero => ⟨.running 1, .zero, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem to_master_exact (used : Nat) (master : BitString) (state rest : List Symbol) :
    steps toMaster ⟨.running 0, fromRight
      (OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state)) (.mark :: rest)⟩
      (master.length + used + 4) =
      ⟨.halted .accept, fromRight (.mark :: state)
        (master.map bitToSymbol ++ .mark :: (List.replicate (used + 1) .zero ++ .mark :: rest))⟩ := by
  let Z := List.replicate (used + 1) Symbol.zero
  let W := master.map bitToSymbol
  have h0 := step_left toMaster 0 .mark .mark (.running 1) (Z ++ .mark :: (W.reverse ++ .mark :: state)) rest rfl
  have h1 := scan_left toMaster 1 id Z (.mark :: (W.reverse ++ .mark :: state)) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, Z] at h1
  have h2 := step_fromLeft toMaster 1 .mark .mark (.running 2) (W.reverse ++ .mark :: state)
    (Z ++ .mark :: rest) rfl
  have h3 := scan_left toMaster 2 id W.reverse (.mark :: state) (.mark :: (Z ++ .mark :: rest)) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse] at h3
  have h4 := step_right toMaster 2 .mark .mark (.halted .accept) state
    (W ++ .mark :: (Z ++ .mark :: rest)) rfl
  have ht := chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4
  simpa [Z, W, OuterCounter.frame, List.replicate_succ, List.append_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem from_master_exact (used : Nat) (master : BitString) (state rest : List Symbol) :
    steps fromMaster ⟨.running 0, fromRight (.mark :: state)
      (master.map bitToSymbol ++ .mark :: (List.replicate (used + 1) .zero ++ .mark :: rest))⟩
      (master.length + used + 3) = ⟨.halted .accept, fromRight
        (OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state)) (.mark :: rest)⟩ := by
  let Z := List.replicate (used + 1) Symbol.zero
  let W := master.map bitToSymbol
  have h0 := scan_right fromMaster 0 id W (.mark :: state) (.mark :: (Z ++ .mark :: rest)) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id] at h0
  have h1 := step_right fromMaster 0 .mark .mark (.running 1) (W.reverse ++ .mark :: state)
    (Z ++ .mark :: rest) rfl
  have h2 := scan_right fromMaster 1 id Z (.mark :: (W.reverse ++ .mark :: state)) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, Z] at h2
  have h3 : steps fromMaster ⟨.running 1, fromRight
      (Z ++ .mark :: (W.reverse ++ .mark :: state)) (.mark :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight (Z ++ .mark :: (W.reverse ++ .mark :: state)) (.mark :: rest)⟩ := rfl
  simpa [Z, W, OuterCounter.frame, List.replicate_succ, List.append_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    chain (chain (chain h0 (k := 1) h1) h2) h3

def enter : TM 8 := seq (FixedFrameScan.leftMachine 5) enterBound
def visitTail : TM 13 := seq MarkedReturn.visit toMaster
def visit : TM 21 := seq enter visitTail
def returnHead : TM 12 := seq fromMaster MarkedReturn.returnMachine
def leave : TM 7 := seq leaveBound (FixedFrameScan.rightMachine 5)
def returnMachine : TM 19 := seq returnHead leave
def machine : TM 40 := seq visit returnMachine

theorem input_layout (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) :
    inputTape spare index clock bound gap used bits master word state data =
      PositionRegister.layout spare index
        (SavedWindow.frame bits clock (description bound gap used word
          ((master.map bitToSymbol).reverse ++ .mark :: state))) data := by
  simp [inputTape, path, fields, FixedFrameScan.word, PositionRegister.layout_eq,
    SavedWindow.frame, ClockInputCopy.olderFrame, fromLeft, fromRight, List.append_assoc]

theorem enter_run (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) :
    ∃ k, k ≤ (path spare index clock bits).length + gap + bound + 3 ∧
      steps enter ⟨.running enter.start, inputTape spare index clock bound gap used bits master word state data⟩ k =
        ⟨.halted .accept, MarkedReturn.inputTape (middle word)
          (OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state))
          (tail spare index clock bound gap bits data)⟩ := by
  let O := (master.map bitToSymbol).reverse ++ .mark :: state
  let R := (path spare index clock bits).reverse ++ data
  have h0 := FixedFrameScan.left_exact 5 (fields spare index clock bits)
    (description bound gap used word O) data (by simp [fields]) (fields_clean spare index clock bits)
  have h1 := enter_bound_exact bound gap
    ((word ++ [.one]) ++ TripleMark.delimiter ++ OuterCounter.frame used 0 O) R
  have he : List.replicate bound Symbol.one =
      .one :: .one :: .one :: .one :: .one :: List.replicate (bound - 5) .one := by
    calc
      _ = List.replicate 5 .one ++ List.replicate (bound - 5) .one := by
        rw [List.replicate_append_replicate]
        congr 1; omega
      _ = _ := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  have hout : fromRight (.mark :: ((word ++ [.one]) ++ TripleMark.delimiter ++ OuterCounter.frame used 0 O))
      (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: R) =
      MarkedReturn.inputTape (middle word) (OuterCounter.frame used 0 O)
        (tail spare index clock bound gap bits data) := by
    simp only [he, MarkedReturn.inputTape, middle, tail, R, List.cons_append, List.append_assoc]
  rw [hout] at h1
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs (FixedFrameScan.leftMachine 5) enterBound _ _ _
    ((path spare index clock bits).length + 1) (gap + bound + 2) .accept h0 (by
      simpa only [description, middle, List.cons_append, List.append_assoc, fromLeft, fromRight, R] using h1)
  exact ⟨k, by omega, ht⟩

theorem visit_run (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (path spare index clock bits).length + gap + bound + word.length + master.length + used + 20 ∧
      steps visit ⟨.running visit.start, inputTape spare index clock bound gap used bits master word state data⟩ k =
        ⟨.halted .accept, masterTape spare index clock bound gap used bits master word state data⟩ := by
  let O := OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state)
  let T := tail spare index clock bound gap bits data
  obtain ⟨i, hi, h0⟩ := enter_run spare index clock bound gap used bits master word state data hb
  obtain ⟨j, hj, h1⟩ := MarkedReturn.visit_run (middle word) O T (FrameRoutes.outward hw)
  have h2 := to_master_exact used master state
    (.mark :: .mark :: ((.one :: middle word).reverse ++ TripleMark.delimiter ++ .one :: T))
  obtain ⟨a, ha, h3⟩ := seq_bounded_runs MarkedReturn.visit toMaster _ _ _ j
    (master.length + used + 4) .accept h1 h2
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs enter visitTail _ _ _ i a .accept h0 h3
  refine ⟨k, ?_, ?_⟩
  · simp only [middle, List.length_cons, List.length_append, List.length_nil] at hj
    omega
  · simpa only [masterTape, continuation, TripleMark.delimiter, T, List.cons_append, List.append_assoc] using ht

theorem leave_run (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) :
    ∃ k, k ≤ bound + gap + (path spare index clock bits).length + 2 ∧
      steps leave ⟨.running leave.start, MarkedReturn.inputTape (middle word)
        (OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state))
        (tail spare index clock bound gap bits data)⟩ k =
        ⟨.halted .accept, inputTape spare index clock bound gap used bits master word state data⟩ := by
  let O := (master.map bitToSymbol).reverse ++ .mark :: state
  let F : List (List Symbol) := [bits.map bitToSymbol, List.replicate bits.length .blank,
    List.replicate clock .one, List.replicate spare .zero, List.replicate index .one]
  have hc : FixedFrameScan.Clean F := by
    intro field hf s hs
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide
    all_goals obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide
  have he : List.replicate bound Symbol.one =
      .one :: .one :: .one :: .one :: .one :: List.replicate (bound - 5) .one := by
    calc
      _ = List.replicate 5 .one ++ List.replicate (bound - 5) .one := by
        rw [List.replicate_append_replicate]
        congr 1; omega
      _ = _ := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  have h0 := leave_bound_exact bound gap
    (middle word ++ TripleMark.delimiter ++ OuterCounter.frame used 0 O)
    ((path spare index clock bits).reverse ++ data)
  have h1 := FixedFrameScan.right_exact 5 F data (description bound gap used word O) (by simp [F]) hc
  have hlen : (FixedFrameScan.word F).length = (path spare index clock bits).length := by
    simp [F, path, fields, FixedFrameScan.word]; omega
  rw [hlen] at h1
  have hin : fromRight (middle word ++ TripleMark.delimiter ++ OuterCounter.frame used 0 O)
      (List.replicate bound .one ++ List.replicate gap .blank ++
        .mark :: ((path spare index clock bits).reverse ++ data)) =
      MarkedReturn.inputTape (middle word) (OuterCounter.frame used 0 O)
        (tail spare index clock bound gap bits data) := by
    simp only [he, MarkedReturn.inputTape, tail, List.cons_append, List.append_assoc]
  rw [hin] at h0
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs leaveBound (FixedFrameScan.rightMachine 5) _ _ _
    (bound + gap + 1) ((path spare index clock bits).length + 1) .accept h0 (by
      simpa [F, path, fields, FixedFrameScan.word, description, List.reverse_cons,
        List.reverse_append, List.append_assoc] using h1)
  refine ⟨k, by omega, ?_⟩
  simpa [inputTape, F, O, description, path, fields, FixedFrameScan.word, List.reverse_cons,
    List.reverse_append, List.append_assoc, fromLeft, fromRight] using ht

theorem return_run (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (path spare index clock bits).length + gap + bound + word.length + master.length + used + 18 ∧
      steps returnMachine ⟨.running returnMachine.start,
        masterTape spare index clock bound gap used bits master word state data⟩ k =
        ⟨.halted .accept, inputTape spare index clock bound gap used bits master word state data⟩ := by
  let O := OuterCounter.frame used 0 ((master.map bitToSymbol).reverse ++ .mark :: state)
  let T := tail spare index clock bound gap bits data
  have h0 := from_master_exact used master state
    (.mark :: .mark :: ((.one :: middle word).reverse ++ TripleMark.delimiter ++ .one :: T))
  obtain ⟨j, hj, h1⟩ := MarkedReturn.return_run (middle word) O T (FrameRoutes.inward hw)
  obtain ⟨a, ha, h2⟩ := seq_bounded_runs fromMaster MarkedReturn.returnMachine _ _ _
    (master.length + used + 3) j .accept h0 h1
  obtain ⟨i, hi, h3⟩ := leave_run spare index clock bound gap used bits master word state data hb
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs returnHead leave _ _ _ a i .accept h2 h3
  refine ⟨k, ?_, ?_⟩
  · simp only [middle, List.length_cons, List.length_append, List.length_nil] at hj
    omega
  · simpa only [masterTape, continuation, TripleMark.delimiter, T, List.cons_append, List.append_assoc] using ht

theorem round_trip (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * ((path spare index clock bits).length + gap + bound + word.length + master.length + used) + 38 ∧
      steps machine ⟨.running machine.start, inputTape spare index clock bound gap used bits master word state data⟩ k =
        ⟨.halted .accept, inputTape spare index clock bound gap used bits master word state data⟩ := by
  obtain ⟨i, hi, h0⟩ := visit_run spare index clock bound gap used bits master word state data hb hw
  obtain ⟨j, hj, h1⟩ := return_run spare index clock bound gap used bits master word state data hb hw
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs visit returnMachine _ _ _ i j .accept h0 h1
  exact ⟨k, by omega, ht⟩

/-- Explicit surplus blanks left by state replacement are harmless. -/
theorem return_equiv (spare index clock bound gap used : Nat) (bits master : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : Tape.TapeEquiv input (masterTape spare index clock bound gap used bits master word state data)) :
    ∃ k, k ≤ (path spare index clock bits).length + gap + bound + word.length + master.length + used + 18 ∧
      (steps returnMachine ⟨.running returnMachine.start, input⟩ k).state = .halted .accept ∧
      Tape.TapeEquiv (steps returnMachine ⟨.running returnMachine.start, input⟩ k).tape
        (inputTape spare index clock bound gap used bits master word state data) := by
  obtain ⟨k, hk, ht⟩ := return_run spare index clock bound gap used bits master word state data hb hw
  have he := steps_TapeEquiv returnMachine (.running returnMachine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

end PNP.TM.MasterRoute
