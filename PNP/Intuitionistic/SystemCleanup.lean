import PNP.Intuitionistic.NormalizedSystemWriter

/-! Erase a completed writer's source and registers, leaving only its binary
output. The left source segment must contain no blanks and have no exterior
data. The six-state machine physically erases the workspace; TapeEquiv only
discards the resulting explicit blanks. -/

namespace PNP.Intuitionistic.SATArithmetic.SystemCleanup

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity

def machine : TM 6 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one | 1, .mark => ⟨.running 1, .blank, .left⟩
    | 1, .blank => ⟨.running 2, .blank, .right⟩
    | 2, .blank => ⟨.running 2, .blank, .right⟩
    | 2, .mark => ⟨.running 3, .blank, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, .blank, .right⟩
    | 3, .mark => ⟨.running 4, .blank, .right⟩
    | 4, .mark => ⟨.running 5, .blank, .right⟩
    | 5, .one => ⟨.running 5, .blank, .right⟩
    | 5, .mark => ⟨.halted .accept, .blank, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem erase_left (left rest : List Symbol) (h : ∀ s ∈ left, s ≠ .blank) :
    steps machine ⟨.running machine.start, fromRight left (.one :: rest)⟩ (2 * left.length + 3) =
      ⟨.running 3, fromRight (List.replicate (left.length + 2) .blank) rest⟩ := by
  have hstart := step_left machine 0 .one .mark (.running 1) left rest rfl
  have hscan := scan_left machine 1 (fun _ => .blank) left [] (.mark :: rest) (by
    intro s hs
    have hn := h s hs
    cases s <;> simp_all [machine])
  simp only [List.append_nil, List.map_const', List.reverse_replicate] at hscan
  have hturn : steps machine ⟨.running 1,
      fromLeft [] (List.replicate left.length .blank ++ .mark :: rest)⟩ 1 =
      ⟨.running 2, fromRight [.blank] (List.replicate left.length .blank ++ .mark :: rest)⟩ := by
    cases left <;> rfl
  have hreturn := scan_right machine 2 (fun _ => .blank) (List.replicate left.length .blank)
    [.blank] (.mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_const', List.length_replicate, List.reverse_replicate] at hreturn
  have hend := step_right machine 2 .mark .blank (.running 3)
    (List.replicate left.length .blank ++ [.blank]) rest rfl
  have hr := chain (chain (chain (chain (j := 1) hstart hscan) hturn) hreturn) (k := 1) hend
  have htime : 1 + left.length + 1 + left.length + 1 = 2 * left.length + 3 := by omega
  rw [htime] at hr
  have hb : Symbol.blank :: (List.replicate left.length .blank ++ [.blank]) =
      List.replicate (left.length + 2) .blank := by
    rw [← List.replicate_succ']
    rfl
  rw [hb] at hr
  exact hr

theorem erase_right (unread : BitString) (base cleared : Nat) (tail : List Symbol) :
    steps machine ⟨.running 3, fromRight (List.replicate cleared .blank)
      (unread.map bitToSymbol ++ .mark :: .mark :: (List.replicate base .one ++ .mark :: tail))⟩
      (unread.length + base + 3) =
      ⟨.halted .accept, fromRight (List.replicate (cleared + unread.length + base + 3) .blank) tail⟩ := by
  let rest := List.replicate base Symbol.one ++ .mark :: tail
  have hscan := scan_right machine 3 (fun _ => .blank) (unread.map bitToSymbol)
    (List.replicate cleared .blank) (.mark :: .mark :: rest) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_const', List.length_map, List.reverse_replicate,
    List.replicate_append_replicate] at hscan
  have hmark := step_right machine 3 .mark .blank (.running 4)
    (List.replicate (unread.length + cleared) .blank) (.mark :: rest) rfl
  have hzero := step_right machine 4 .mark .blank (.running 5)
    (.blank :: List.replicate (unread.length + cleared) .blank) rest rfl
  have hbase := scan_right machine 5 (fun _ => .blank) (List.replicate base .one)
    (.blank :: .blank :: List.replicate (unread.length + cleared) .blank) (.mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_const', List.length_replicate, List.reverse_replicate] at hbase
  have hend := step_right machine 5 .mark .blank (.halted .accept)
    (List.replicate base .blank ++ .blank :: .blank :: List.replicate (unread.length + cleared) .blank) tail rfl
  have hr := chain (chain (chain (chain hscan (k := 1) hmark) (k := 1) hzero) hbase) (k := 1) hend
  have htime : unread.length + 1 + 1 + base + 1 = unread.length + base + 3 := by omega
  rw [htime] at hr
  simpa only [rest, ← List.replicate_succ, List.replicate_append_replicate,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def runtime (left remaining base : Nat) : Nat := 2 * left + remaining + base + 6

theorem run (unread : BitString) (base : Nat) (word : BitString) (capacity : Nat)
    (left : List Symbol) (h : ∀ s ∈ left, s ≠ .blank) :
    steps machine ⟨.running machine.start, StreamGuard.cursor (true :: unread) 0 base word capacity left []⟩
      (runtime left.length unread.length base) =
      ⟨.halted .accept, fromRight (List.replicate (left.length + unread.length + base + 5) .blank)
        (word.map bitToSymbol ++ List.replicate capacity .blank)⟩ := by
  let tail := word.map bitToSymbol ++ List.replicate capacity Symbol.blank
  let rest := unread.map bitToSymbol ++ .mark :: .mark :: (List.replicate base .one ++ .mark :: tail)
  have hr := chain (erase_left left rest h) (erase_right unread base (left.length + 2) tail)
  simpa only [runtime, rest, tail, StreamGuard.cursor, StreamGuard.registers, RemoteAdd.suffix,
    List.map_cons, bitToSymbol, List.cons_append, List.replicate_zero, List.nil_append,
    List.append_nil, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem output_equiv (word : BitString) (cleared capacity : Nat) :
    TapeEquiv (fromRight (List.replicate cleared .blank)
      (word.map bitToSymbol ++ List.replicate capacity .blank)) (initTape word) := by
  cases word with
  | nil =>
      cases capacity with
      | zero => exact ⟨rfl, blanks_equiv cleared, ListEquiv.refl _⟩
      | succ capacity => exact ⟨rfl, blanks_equiv cleared, blanks_equiv capacity⟩
  | cons b word => exact ⟨rfl, blanks_equiv cleared, trailing_blanks_equiv _ capacity⟩

theorem clean_run (unread : BitString) (base : Nat) (word : BitString) (capacity : Nat)
    (left : List Symbol) (h : ∀ s ∈ left, s ≠ .blank) :
    ∃ actual, steps machine ⟨.running machine.start, StreamGuard.cursor (true :: unread) 0 base word capacity left []⟩
      (runtime left.length unread.length base) = ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (initTape word) :=
  ⟨_, run unread base word capacity left h, output_equiv word _ capacity⟩

def polynomial : Polynomial := [6, 2]

theorem runtime_le (left remaining base n : Nat) (h : left + remaining + base ≤ n) :
    runtime left remaining base ≤ polynomial.eval n := by
  have hp : polynomial.eval n = 2 * n + 6 := by simp [polynomial, Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [runtime, hp]
  omega

end PNP.Intuitionistic.SATArithmetic.SystemCleanup
