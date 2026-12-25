import PNP.TM.SegmentScan
import PNP.PrefixCode
import PNP.TM.Transducer

/-!
# A fixed machine for indexing a unary table on tape

The six-state machine receives a unary index and a list of unary fields on
tape. It crosses off one index cell for each skipped field, erases skipped
fields, and moves the table cursor to the next field. Successful termination
leaves the head on the selected field. Neither the index nor the table is
compiled into its finite control.

Layout, in physical left-to-right order:
`mark | crossed-off zeros | remaining ones | blank | erased blanks | mark | fields`.
The head starts at the first counter cell (the separator when the counter is
empty). The first mark anchors return scans; the second marks the table cursor.
The theorems require this prepared layout. Constructing it from raw input and
restoring the destructively traversed table are separate obligations.
-/

namespace PNP.TM.UnaryLookup

open SegmentScan
open PNP.Strings

def machine : TM 6 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .zero => ⟨.running 0, .zero, .right⟩
    | 0, .one => ⟨.running 1, .zero, .right⟩
    | 0, .blank => ⟨.running 4, .blank, .right⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 1, s => ⟨.running 1, s, .right⟩
    | 2, .one => ⟨.running 2, .blank, .right⟩
    | 2, .zero => ⟨.running 3, .mark, .left⟩
    | 3, .mark => ⟨.running 0, .mark, .right⟩
    | 3, s => ⟨.running 3, s, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .right⟩
    | 4, s => ⟨.running 4, s, .right⟩
    | 5, .zero => ⟨.halted .accept, .zero, .stay⟩
    | 5, .one => ⟨.halted .accept, .one, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def field (value : Nat) : List Symbol := List.replicate value .one ++ [.zero]

def fields (values : List Nat) : List Symbol := values.flatMap field

@[simp] theorem field_length (value : Nat) : (field value).length = value + 1 := by
  simp [field]

@[simp] theorem fields_append (xs ys : List Nat) : fields (xs ++ ys) = fields xs ++ fields ys := by
  simp [fields]

@[simp] theorem fields_cons (a : Nat) (xs : List Nat) : fields (a :: xs) = field a ++ fields xs := rfl

def layout (used remaining gap : Nat) (table : List Symbol)
    (leftFrame : List Symbol := []) : Tape :=
  fromRight (.mark :: leftFrame) (List.replicate used .zero ++ List.replicate remaining .one ++
    .blank :: (List.replicate gap .blank ++ .mark :: table))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem count_zeros (used : Nat) (left rest : List Symbol) :
    steps machine ⟨.running 0, fromRight left (List.replicate used .zero ++ rest)⟩ used =
      ⟨.running 0, fromRight (List.replicate used .zero ++ left) rest⟩ := by
  simpa using scan_right machine 0 id (List.replicate used .zero) left rest
    (fun s hs => by simp only [List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; rfl)

private theorem seek_right (q : Fin 6) (hq : q = 1 ∨ q = 4)
    (word left rest : List Symbol) (hword : ∀ s ∈ word, s ≠ .mark) :
    steps machine ⟨.running q, fromRight left (word ++ rest)⟩ word.length =
      ⟨.running q, fromRight (word.reverse ++ left) rest⟩ := by
  simpa using scan_right machine q id word left rest (by
    intro s hs
    have hm := hword s hs
    rcases hq with rfl | rfl <;> cases s <;> simp_all [machine])

private theorem erase_ones (value : Nat) (left rest : List Symbol) :
    steps machine ⟨.running 2, fromRight left (List.replicate value .one ++ rest)⟩ value =
      ⟨.running 2, fromRight (List.replicate value .blank ++ left) rest⟩ := by
  simpa using scan_right machine 2 (fun _ => .blank) (List.replicate value .one) left rest
    (fun s hs => by simp only [List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; rfl)

private theorem return_left (word left rest : List Symbol) (hword : ∀ s ∈ word, s ≠ .mark) :
    steps machine ⟨.running 3, fromLeft (word ++ left) rest⟩ word.length =
      ⟨.running 3, fromLeft left (word.reverse ++ rest)⟩ := by
  simpa using scan_left machine 3 id word left rest (by
    intro s hs
    have hm := hword s hs
    cases s <;> simp_all [machine])

/-- One complete iteration: decrement the on-tape index and skip one field.
    The count is in actual `steps machine`, including both shuttle scans. -/
theorem skip_field (used remaining gap value : Nat) (rest : List Symbol) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used (remaining + 1) gap (field value ++ rest) leftFrame⟩
      (2 * (used + remaining + gap + value + 4)) =
      ⟨.running 0, layout (used + 1) remaining (gap + value + 1) rest leftFrame⟩ := by
  let seekWord := List.replicate remaining Symbol.one ++
    Symbol.blank :: List.replicate gap Symbol.blank
  let backWord := List.replicate value Symbol.blank ++ Symbol.blank ::
    (seekWord.reverse ++ List.replicate (used + 1) Symbol.zero)
  have hseekWord : ∀ s ∈ seekWord, s ≠ .mark := by
    intro s hs hm
    subst s
    simp [seekWord] at hs
  have hbackWord : ∀ s ∈ backWord, s ≠ .mark := by
    intro s hs hm
    subst s
    simp [backWord, seekWord] at hs
  have h0 := count_zeros used (.mark :: leftFrame)
    (List.replicate (remaining + 1) .one ++ .blank ::
      (List.replicate gap .blank ++ .mark :: (field value ++ rest)))
  have h1 := step_right machine 0 .one .zero (.running 1)
    (List.replicate used .zero ++ (.mark :: leftFrame)) (seekWord ++ .mark :: (field value ++ rest)) rfl
  have hseek := seek_right 1 (Or.inl rfl) seekWord
    (List.replicate (used + 1) .zero ++ (.mark :: leftFrame)) (.mark :: (field value ++ rest)) hseekWord
  have hmark := step_right machine 1 .mark .blank (.running 2)
    (seekWord.reverse ++ List.replicate (used + 1) .zero ++ (.mark :: leftFrame)) (field value ++ rest) rfl
  have herase := erase_ones value
    (.blank :: (seekWord.reverse ++ List.replicate (used + 1) .zero ++ (.mark :: leftFrame))) (.zero :: rest)
  have hzero := step_left machine 2 .zero .mark (.running 3) (backWord ++ (.mark :: leftFrame)) rest rfl
  have hback := return_left backWord (.mark :: leftFrame) (.mark :: rest) hbackWord
  have hhome := step_right machine 3 .mark .mark (.running 0) leftFrame (backWord.reverse ++ .mark :: rest) rfl
  have hfirst : steps machine ⟨.running 0, layout used (remaining + 1) gap (field value ++ rest) leftFrame⟩
      (used + 1) =
      ⟨.running 1, fromRight (List.replicate (used + 1) .zero ++ (.mark :: leftFrame))
        (seekWord ++ .mark :: (field value ++ rest))⟩ := by
    simp only [layout, List.append_assoc]
    apply chain h0
    simpa [seekWord, List.replicate_succ, List.append_assoc] using h1
  have hmiddle : steps machine
      ⟨.running 1, fromRight (List.replicate (used + 1) .zero ++ (.mark :: leftFrame))
        (seekWord ++ .mark :: (field value ++ rest))⟩
      (seekWord.length + 1 + value + 1) =
      ⟨.running 3, fromLeft (backWord ++ (.mark :: leftFrame)) (.mark :: rest)⟩ := by
    apply chain (chain (chain hseek (by simpa [List.append_assoc] using hmark))
      (by simpa [field] using herase))
    simpa [backWord, List.append_assoc] using hzero
  have hlast := chain (k := 1) hback hhome
  have htotal := chain (chain hfirst hmiddle) hlast
  have htime : used + 1 + (seekWord.length + 1 + value + 1) + (backWord.length + 1) =
      2 * (used + remaining + gap + value + 4) := by
    simp [seekWord, backWord]
    omega
  rw [htime] at htotal
  have hgap : List.replicate gap Symbol.blank ++ Symbol.blank :: List.replicate value Symbol.blank =
      List.replicate (gap + value + 1) Symbol.blank := by
    rw [← List.replicate_succ, List.replicate_append_replicate]
    congr 1
  simpa [layout, backWord, seekWord, List.reverse_append, List.append_assoc, hgap] using htotal

/-- Tape at the selected field. The used counter and skipped fields remain
    to the left as zero cells and erased blank cells, respectively. -/
def selectedTape (used gap : Nat) (table : List Symbol)
    (leftFrame : List Symbol := []) : Tape :=
  fromRight (.mark :: (List.replicate gap .blank ++
    .blank :: (List.replicate used .zero ++ (.mark :: leftFrame)))) table

theorem locate (used gap : Nat) (table : List Symbol) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used 0 gap table leftFrame⟩ (used + gap + 2) =
      ⟨.running 5, selectedTape used gap table leftFrame⟩ := by
  have h0 := count_zeros used (.mark :: leftFrame) (.blank :: (List.replicate gap .blank ++ .mark :: table))
  have h1 := step_right machine 0 .blank .blank (.running 4)
    (List.replicate used .zero ++ (.mark :: leftFrame)) (List.replicate gap .blank ++ .mark :: table) rfl
  have hseek := seek_right 4 (Or.inr rfl) (List.replicate gap .blank)
    (.blank :: (List.replicate used .zero ++ (.mark :: leftFrame))) (.mark :: table)
    (by intro s hs hm; subst s; simp at hs)
  have hmark := step_right machine 4 .mark .mark (.running 5)
    (List.replicate gap .blank ++ .blank :: (List.replicate used .zero ++ (.mark :: leftFrame))) table rfl
  have htotal := chain (chain (k := 1) h0 h1)
    (chain (k := 1) hseek (by simpa using hmark))
  simpa [layout, selectedTape, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

theorem locate_field (used gap value : Nat) (rest : List Symbol) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used 0 gap (field value ++ rest) leftFrame⟩ (used + gap + 3) =
      ⟨.halted .accept, selectedTape used gap (field value ++ rest) leftFrame⟩ := by
  have h := locate used gap (field value ++ rest) leftFrame
  have hs : step machine ⟨.running 5, selectedTape used gap (field value ++ rest) leftFrame⟩ =
      ⟨.halted .accept, selectedTape used gap (field value ++ rest) leftFrame⟩ := by
    cases value <;> rfl
  exact chain (k := 1) h hs

theorem locate_empty (used gap : Nat) :
    steps machine ⟨.running 0, layout used 0 gap []⟩ (used + gap + 3) =
      ⟨.halted .reject, selectedTape used gap []⟩ :=
  chain (k := 1) (locate used gap []) rfl

theorem locate_missing (used gap : Nat) (table : List Symbol)
    (hempty : (fromRight [] table).head = .blank) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used 0 gap table leftFrame⟩ (used + gap + 3) =
      ⟨.halted .reject, selectedTape used gap table leftFrame⟩ := by
  apply chain (k := 1) (locate used gap table leftFrame)
  cases table with
  | nil => rfl
  | cons s rest =>
      simp only [fromRight] at hempty
      subst s
      rfl

def missingTape (used remaining gap : Nat) (table : List Symbol)
    (leftFrame : List Symbol := []) : Tape :=
  fromRight (.blank :: ((List.replicate remaining Symbol.one ++ Symbol.blank :: List.replicate gap Symbol.blank).reverse ++
    (List.replicate (used + 1) .zero ++ (.mark :: leftFrame)))) table

theorem skip_missing (used remaining gap : Nat) (table : List Symbol)
    (hempty : (fromRight [] table).head = .blank) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used (remaining + 1) gap table leftFrame⟩
      (used + remaining + gap + 4) =
        ⟨.halted .reject, missingTape used remaining gap table leftFrame⟩ := by
  let word := List.replicate remaining Symbol.one ++
    Symbol.blank :: List.replicate gap Symbol.blank
  have h0 := count_zeros used (.mark :: leftFrame)
    (List.replicate (remaining + 1) .one ++ .blank :: (List.replicate gap .blank ++ (.mark :: table)))
  have h1 := step_right machine 0 .one .zero (.running 1)
    (List.replicate used .zero ++ (.mark :: leftFrame)) (word ++ (.mark :: table)) rfl
  have hseek := seek_right 1 (Or.inl rfl) word
    (List.replicate (used + 1) .zero ++ (.mark :: leftFrame)) (.mark :: table)
    (by intro s hs hm; subst s; simp [word] at hs)
  have hmark := step_right machine 1 .mark .blank (.running 2)
    (word.reverse ++ (List.replicate (used + 1) .zero ++ (.mark :: leftFrame))) table rfl
  have hfirst : steps machine ⟨.running 0, layout used (remaining + 1) gap table leftFrame⟩ (used + 1) =
      ⟨.running 1, fromRight (List.replicate (used + 1) .zero ++ (.mark :: leftFrame)) (word ++ (.mark :: table))⟩ := by
    simp only [layout, List.append_assoc]
    apply chain h0
    simpa [word, List.replicate_succ, List.append_assoc] using h1
  let finalTape := fromRight
    (.blank :: (word.reverse ++ (List.replicate (used + 1) .zero ++ (.mark :: leftFrame)))) table
  have hhalt : step machine ⟨.running 2, finalTape⟩ = ⟨.halted .reject, finalTape⟩ := by
    cases table with
    | nil => rfl
    | cons s rest =>
        simp only [fromRight] at hempty
        subst s
        rfl
  have htotal := chain (chain (k := 1) (chain hfirst hseek) hmark) (k := 1) hhalt
  simpa [missingTape, finalTape, word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

theorem skip_empty (used remaining gap : Nat) :
    ∃ tape, steps machine ⟨.running 0, layout used (remaining + 1) gap []⟩
      (used + remaining + gap + 4) = ⟨.halted .reject, tape⟩ :=
  ⟨_, skip_missing used remaining gap [] rfl⟩

/-- Uniform time bound for valid prepared tables, including every out-of-range
    index. The budget includes the counter and the entire encoded table. -/
theorem lookup_run (used index gap : Nat) (values : List Nat) (budget : Nat)
    (hb : 2 * (used + index + gap + (fields values).length + 4) ≤ budget) :
    ∃ k tape, k ≤ (index + 1) * budget ∧
      steps machine ⟨.running 0, layout used index gap (fields values)⟩ k =
        ⟨.halted (if values[index]?.isSome then .accept else .reject), tape⟩ := by
  induction index generalizing used gap values with
  | zero =>
      cases values with
      | nil => exact ⟨used + gap + 3, _, by simpa using (show used + gap + 3 ≤ budget by
          simp [fields] at hb; omega), locate_empty used gap⟩
      | cons value rest =>
          refine ⟨used + gap + 3, _, ?_, locate_field used gap value (fields rest)⟩
          simp only [Nat.zero_add, Nat.one_mul]
          omega
  | succ index ih =>
      cases values with
      | nil =>
          obtain ⟨tape, ht⟩ := skip_empty used index gap
          refine ⟨used + index + gap + 4, tape, ?_, ht⟩
          have hfirst : used + index + gap + 4 ≤ budget := by simp [fields] at hb; omega
          have hm := Nat.mul_le_mul_right budget (show 1 ≤ index + 1 + 1 by omega)
          simp only [Nat.one_mul] at hm
          omega
      | cons value rest =>
          have hsize : 2 * (used + 1 + index + (gap + value + 1) + (fields rest).length + 4) ≤ budget := by
            simp only [fields_cons, List.length_append, field_length] at hb
            omega
          obtain ⟨k, tape, hk, ht⟩ := ih (used + 1) (gap + value + 1) rest hsize
          refine ⟨2 * (used + index + gap + value + 4) + k, tape, ?_, ?_⟩
          · have hstep : 2 * (used + index + gap + value + 4) ≤ budget := by omega
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · exact chain (skip_field used index gap value (fields rest)) ht

/-- Exact time to reach a field after a given prefix. The value of the selected
    field does not enter the time: this routine locates it for a later reader. -/
def selectTime (used gap : Nat) : List Nat → Nat
  | [] => used + gap + 3
  | value :: pre => 2 * (used + pre.length + gap + value + 4) +
      selectTime (used + 1) (gap + value + 1) pre

/-- Successful selection preserves arbitrary workspace behind the left anchor
    and leaves the supplied suffix exactly as it was. -/
theorem select_suffix (used gap : Nat) (pre : List Nat) (value : Nat) (rest : List Symbol)
    (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used pre.length gap (fields pre ++ field value ++ rest) leftFrame⟩
      (selectTime used gap pre) =
      ⟨.halted .accept, selectedTape (used + pre.length) (gap + (fields pre).length)
        (field value ++ rest) leftFrame⟩ := by
  induction pre generalizing used gap with
  | nil => simpa [fields, selectTime] using locate_field used gap value rest leftFrame
  | cons a pre ih =>
      have h := chain (skip_field used pre.length gap a (fields pre ++ field value ++ rest) leftFrame)
        (ih (used + 1) (gap + a + 1))
      simpa [selectTime, fields_cons, List.length_append, field_length, List.append_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem select_exact (used gap : Nat) (pre : List Nat) (value : Nat) (rest : List Nat) :
    steps machine ⟨.running 0, layout used pre.length gap (fields (pre ++ value :: rest))⟩
      (selectTime used gap pre) =
      ⟨.halted .accept, selectedTape (used + pre.length) (gap + (fields pre).length)
        (field value ++ fields rest)⟩ := by
  simpa [List.append_assoc] using select_suffix used gap pre value (fields rest)

theorem selectTime_bound (used gap : Nat) (pre : List Nat) :
    selectTime used gap pre ≤
      2 * (used + pre.length + gap + (fields pre).length + 4) * (pre.length + 1) := by
  induction pre generalizing used gap with
  | nil => simp [selectTime, fields]; omega
  | cons a pre ih =>
      have ht := ih (used + 1) (gap + a + 1)
      let size := used + (a :: pre).length + gap + (fields (a :: pre)).length + 4
      have heq : used + 1 + pre.length + (gap + a + 1) + (fields pre).length + 4 = size := by
        simp [size]
        omega
      rw [heq] at ht
      have hs : 2 * (used + pre.length + gap + a + 4) ≤ 2 * size := by
        dsimp [size]
        simp only [List.length_append, field_length]
        omega
      change 2 * (used + pre.length + gap + a + 4) +
        selectTime (used + 1) (gap + a + 1) pre ≤ 2 * size * (pre.length + 1 + 1)
      rw [Nat.mul_succ (2 * size) (pre.length + 1)]
      omega

/-- Quadratic upper bound in the initial prepared tape span. -/
theorem lookup_quadratic (index : Nat) (values : List Nat) :
    ∃ k tape, k ≤ 2 * (index + (fields values).length + 4) *
        (index + (fields values).length + 4) ∧
      steps machine ⟨.running machine.start, layout 0 index 0 (fields values)⟩ k =
        ⟨.halted (if values[index]?.isSome then .accept else .reject), tape⟩ := by
  obtain ⟨k, tape, hk, ht⟩ := lookup_run 0 index 0 values
    (2 * (index + (fields values).length + 4)) (by simp)
  refine ⟨k, tape, Nat.le_trans hk ?_, ht⟩
  rw [Nat.mul_comm (index + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem layout_span (used index gap : Nat) (table : List Symbol) :
    tapeSpan (layout used index gap table) = used + index + gap + table.length + 3 := by
  have hspan (left future : List Symbol) (h : future ≠ []) :
      tapeSpan (fromRight left future) = left.length + future.length := by
    cases future with
    | nil => contradiction
    | cons _ _ => simp [fromRight, tapeSpan]; omega
  rw [layout, hspan]
  · simp; omega
  · simp

/-- Interpret the field under the final head. This is a specification reader;
    implementing its decoding as another tape routine remains separate. -/
def readField (tape : Tape) : Option Nat := do
  let bits ← readBits (tape.head :: tape.right)
  let (value, _) ← PrefixCode.parseNat bits
  pure value

theorem field_bits (value : Nat) :
    (PrefixCode.encodeNat value).map bitToSymbol = field value := by
  simp [PrefixCode.encodeNat, field, bitToSymbol]

theorem fields_bits (values : List Nat) :
    (PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol = fields values := by
  induction values with
  | nil => rfl
  | cons a rest ih =>
      change (PrefixCode.encodeNat a ++ PrefixCode.encodeItems PrefixCode.nat rest).map bitToSymbol = _
      rw [List.map_append, field_bits, ih, fields_cons]

theorem readField_selected (used gap value : Nat) (rest : List Nat) :
    readField (selectedTape used gap (field value ++ fields rest)) = some value := by
  have hhead : (selectedTape used gap (field value ++ fields rest)).head ::
      (selectedTape used gap (field value ++ fields rest)).right = fields (value :: rest) := by
    cases value <;> rfl
  unfold readField
  rw [hhead, ← fields_bits, readBits_map]
  change (PrefixCode.parseNat (PrefixCode.encodeNat value ++ PrefixCode.encodeItems PrefixCode.nat rest)).bind
    (fun p => some p.1) = some value
  rw [PrefixCode.parseNat_encodeNat]
  rfl

theorem split_at_index {values : List α} {index : Nat} {value : α}
    (h : values[index]? = some value) :
    ∃ pre post, values = pre ++ value :: post ∧ pre.length = index := by
  induction values generalizing index with
  | nil => simp at h
  | cons a values ih =>
      cases index with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h
                subst a
                exact ⟨[], values, rfl, rfl⟩
      | succ index =>
          obtain ⟨pre, post, heq, hlen⟩ := ih (by simpa using h)
          exact ⟨a :: pre, post, by simp [heq], by simp [hlen]⟩

/-- Successful lookup returns the actual indexed value, with a bound in the
    size of the whole supplied table and the unary index. -/
theorem lookup_select {values : List Nat} {index value : Nat}
    (h : values[index]? = some value) :
    ∃ k tape, k ≤ 2 * (index + (fields values).length + 4) *
        (index + (fields values).length + 4) ∧
      steps machine ⟨.running machine.start, layout 0 index 0 (fields values)⟩ k =
        ⟨.halted .accept, tape⟩ ∧ readField tape = some value := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at_index h
  refine ⟨selectTime 0 0 pre, _, ?_, select_exact 0 0 pre value post,
    readField_selected _ _ _ _⟩
  have ht := selectTime_bound 0 0 pre
  have hlen : (fields pre).length ≤ (fields (pre ++ value :: post)).length := by simp
  have hsize : pre.length + (fields pre).length + 4 ≤
      pre.length + (fields (pre ++ value :: post)).length + 4 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsize)
    (show pre.length + 1 ≤ pre.length + (fields (pre ++ value :: post)).length + 4 by omega)
  exact Nat.le_trans (by simpa using ht) hm

end PNP.TM.UnaryLookup
