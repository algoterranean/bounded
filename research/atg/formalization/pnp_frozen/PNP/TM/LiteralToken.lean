import PNP.TM.LiteralIndexClear
import PNP.TM.ExhaustiveSearch

/-! Read a unary formula token, perform assignment lookup, clear the
temporary index and return just after its terminating zero. The assignment
length register is retained. The token supplies j: it is not an input
register or a parameter compiled into the machine. -/
namespace PNP.TM.LiteralToken

open PNP.Strings SegmentScan Tape

def pinned (assignment before : BitString) (length index : Nat) (later : List Symbol) : Tape :=
  OffsetCounter.layout 0 index 0 length []
    (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ .blank :: later))

def seek : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def finish : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.halted .accept, .zero, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem seek_run (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    steps seek ⟨.running seek.start, LiteralIndex.cursor assignment before length index (.zero :: later)⟩
      (before.length + assignment.length + 3) =
      ⟨.halted .accept, pinned assignment before length index later⟩ := by
  let F := LiteralSetup.frame length index
  let A := (assignment.map bitToSymbol).reverse ++ .mark :: F
  have h0 := step_left seek 0 .zero .blank (.running 1)
    ((before.map bitToSymbol).reverse ++ .mark :: A) later rfl
  have h1 := scan_left seek 1 id (before.map bitToSymbol).reverse (.mark :: A) (.blank :: later) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft seek 1 .mark .mark (.running 2) A (before.map bitToSymbol ++ .blank :: later) rfl
  have h3 := scan_left seek 2 id (assignment.map bitToSymbol).reverse (.mark :: F)
    (.mark :: (before.map bitToSymbol ++ .blank :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h3
  have h4 : steps seek ⟨.running 2, fromLeft (.mark :: F)
      (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ .blank :: later))⟩ 1 =
      ⟨.halted .accept, pinned assignment before length index later⟩ := by
    rw [pinned, LiteralSetup.layout_eq]; rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  rwa [show 1 + before.length + 1 + assignment.length + 1 = before.length + assignment.length + 3 by omega] at h

theorem finish_run (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    steps finish ⟨.running finish.start, pinned assignment before length index later⟩
      (assignment.length + before.length + 3) =
      ⟨.halted .accept, LiteralIndex.cursor assignment (before ++ [false]) length index later⟩ := by
  let F := LiteralSetup.frame length index
  let B := before.map bitToSymbol ++ .blank :: later
  have h0 := step_right finish 0 .mark .mark (.running 1) F (assignment.map bitToSymbol ++ .mark :: B) rfl
  have h1 := scan_right finish 1 id (assignment.map bitToSymbol) (.mark :: F) (.mark :: B) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, List.map_id] at h1
  have h2 := step_right finish 1 .mark .mark (.running 2) ((assignment.map bitToSymbol).reverse ++ .mark :: F) B rfl
  have h3 := scan_right finish 2 id (before.map bitToSymbol)
    (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: F)) (.blank :: later) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, List.map_id] at h3
  have h4 := step_right finish 2 .blank .zero (.halted .accept)
    ((before.map bitToSymbol).reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: F)) later rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) (j := 1) h4
  rw [show 1 + assignment.length + 1 + before.length + 1 = assignment.length + before.length + 3 by omega] at h
  simpa only [pinned, LiteralSetup.layout_eq, LiteralIndex.cursor, List.map_append, List.map_cons,
    List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, bitToSymbol] using h

def cleanup : TM 12 := seq LiteralIndexClear.machine finish

theorem cleanup_run (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    ∃ t output, t ≤ 2 * length + 2 * index + 9 + (assignment.length + before.length + 3) ∧
      steps cleanup ⟨.running cleanup.start, pinned assignment before length index later⟩ t =
        ⟨.halted .accept, output⟩ ∧
      TapeEquiv output (LiteralIndex.cursor assignment (before ++ [false]) length 0 later) := by
  have hc := LiteralIndexClear.run length index
    (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ .blank :: later))
  obtain ⟨output, hr, he⟩ := ExhaustiveSearch.run_equiv finish
    (LiteralIndexClear.output_equiv length index _) (finish_run assignment before length 0 later)
  obtain ⟨t, ht, hs⟩ := seq_bounded_runs LiteralIndexClear.machine finish _ _ _
    (2 * length + 2 * index + 9) (assignment.length + before.length + 3) .accept hc hr
  exact ⟨t, output, ht, hs, he⟩

def prepare : TM 17 := seq LiteralIndex.machine seek

/-- Expose the prepared anchor for a parser controller that must route
range failure separately from the truth value of a valid literal. -/
theorem prepare_run (assignment before : BitString) (length count : Nat) (later : List Symbol) :
    ∃ t, t ≤ LiteralIndex.time before.length assignment.length length 0 count +
        before.length + count + assignment.length + 3 ∧
      steps prepare ⟨.running prepare.start, LiteralIndex.cursor assignment before length 0
        (List.replicate count .one ++ .zero :: later)⟩ t =
        ⟨.halted .accept, pinned assignment (before ++ List.replicate count true) length count later⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralIndex.run count assignment before length 0 .zero (Or.inl rfl) later
  simp only [Nat.zero_add, ↓reduceIte] at hr
  obtain ⟨t, ht, hs⟩ := seq_bounded_runs LiteralIndex.machine seek _ _ _ i
    ((before ++ List.replicate count true).length + assignment.length + 3) .accept hr
      (seek_run assignment (before ++ List.replicate count true) length count later)
  exact ⟨t, by simp only [List.length_append, List.length_replicate] at ht; omega, hs⟩

def rangeGuard : TM 58 := WithCleanup.machine LiteralOffset.machine LiteralWorkspaceReset.machine

/-- An independent validity result at the prepared anchor. A false literal
with j<m passes this guard. Both exits retain j for a subsequent truth test. -/
theorem range_run (length index : Nat) (older data : List Symbol) :
    ∃ t, t ≤ LiteralOffset.time length index + LiteralWorkspaceReset.time length index ∧
      steps rangeGuard ⟨.running rangeGuard.start, OffsetCounter.layout 0 index 0 length older data⟩ t =
        ⟨.halted (if index < length then .accept else .reject),
          OffsetCounter.layout 0 index 0 length older data⟩ := by
  by_cases hi : index < length
  · obtain ⟨i, hi', hr⟩ := LiteralOffset.valid length index older data hi
    obtain ⟨j, hj, hs⟩ := LiteralWorkspaceReset.run 0 index (index + 1) (length - index - 1) older data
    have hcap : index + 1 + (length - index - 1) = length := by omega
    simp only [Nat.zero_add, hcap] at hj hs
    obtain ⟨t, ht, he⟩ := WithCleanup.run LiteralOffset.machine LiteralWorkspaceReset.machine _ _ _ i j .accept hr hs
    exact ⟨t, by omega, by simpa only [hi, ↓reduceIte] using he⟩
  · obtain ⟨i, hi', hr⟩ := LiteralOffset.invalid length index older data (by omega)
    obtain ⟨j, hj, hs⟩ := LiteralLookup.cleanup_failure length index older data (by omega)
    obtain ⟨t, ht, he⟩ := WithCleanup.run LiteralOffset.machine LiteralWorkspaceReset.machine _ _ _ i j .reject hr hs
    exact ⟨t, by omega, by simpa only [hi, ↓reduceIte] using he⟩

def machine (polarity : Bool) : TM 272 :=
  seq prepare (WithCleanup.machine (LiteralLookup.machine polarity) cleanup)

def time (width before length count : Nat) : Nat :=
  LiteralIndex.time before width length 0 count + 2 * (width + before + count + 3) +
    LiteralLookup.time length count + 2 * length + 2 * count + 9

/-- The index is read from the preserved unary token, not supplied as a
prepared counter. Rejection includes both a false literal and j>=m; the
full parser must distinguish invalid range when combining clause results. -/
theorem run (polarity : Bool) (a width length count : Nat) (hl : length ≤ width)
    (before : BitString) (later : List Symbol) :
    ∃ t output, t ≤ time width before.length length count ∧
      steps (machine polarity) ⟨.running (machine polarity).start,
        LiteralIndex.cursor (BinaryCounter.bits a width) before length 0 (List.replicate count .one ++ .zero :: later)⟩ t =
        ⟨.halted (if count < length ∧ (a / 2 ^ (length - count - 1) % 2 == 1) = polarity
          then .accept else .reject), output⟩ ∧
      TapeEquiv output (LiteralIndex.cursor (BinaryCounter.bits a width)
        (before ++ List.replicate count true ++ [false]) length 0 later) := by
  let assignment := BinaryCounter.bits a width
  let counted := before ++ List.replicate count true
  obtain ⟨j, hj, hp⟩ := prepare_run assignment before length count later
  obtain ⟨k, hk, ht⟩ := LiteralLookup.run polarity length count a width hl []
    (.mark :: (counted.map bitToSymbol ++ .blank :: later))
  obtain ⟨c, output, hc, he, heq⟩ := cleanup_run assignment counted length count later
  obtain ⟨l, hl', hf⟩ := WithCleanup.run (LiteralLookup.machine polarity) cleanup _ _ _ k c _ ht he
  obtain ⟨t, ht', hs⟩ := seq_bounded_runs prepare (WithCleanup.machine (LiteralLookup.machine polarity) cleanup)
    _ _ _ j l _ hp hf
  refine ⟨t, output, ?_, hs, heq⟩
  simp only [assignment, counted, BinaryCounter.bits_length, List.length_append, List.length_replicate] at hj hc
  unfold time
  omega

theorem time_bound {width before length count bound : Nat}
    (hw : width ≤ bound) (hb : before ≤ bound) (hl : length ≤ bound) (hc : count ≤ bound) :
    time width before length count ≤ 100 * (bound + 1) * (bound + 1) := by
  have hi := Nat.mul_le_mul hc
    (show 2 * (before + width + length + 0) + 2 * count + 13 ≤ 8 * bound + 13 by omega)
  have ht := LiteralLookup.time_bound hl hc
  unfold time LiteralIndex.time
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm bound] at hi ht ⊢
  omega

end PNP.TM.LiteralToken
