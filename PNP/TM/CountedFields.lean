import PNP.TM.UnaryLookupFrames

/-!
# Traverse exactly a declared number of unary fields

The four-state machine crosses off one counter cell per complete field and
moves a cursor mark to that field's terminator. It accepts at the following
cell when the count is exhausted, including when no input remains. Missing
field terminators reject. Consumed field cells become a contiguous blank gap.

The prepared layout is `mark | used zeros | remaining ones | gap blanks |
mark | payload`. Header parsing will create its initial cursor directly.
-/

namespace PNP.TM.CountedFields

open PNP.Strings SegmentScan
open UnaryLookup (field)

def machine : TM 4 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .zero | 0, .blank => ⟨.running 0, s, .right⟩
    | 0, .one => ⟨.running 1, .zero, .right⟩
    | 0, .mark => ⟨.halted .accept, .mark, .right⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 1, s => ⟨.running 1, s, .right⟩
    | 2, .one => ⟨.running 2, .blank, .right⟩
    | 2, .zero => ⟨.running 3, .mark, .left⟩
    | 3, .mark => ⟨.running 0, .mark, .right⟩
    | 3, s => ⟨.running 3, s, .left⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def layout (used remaining gap : Nat) (table leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (List.replicate used .zero ++ List.replicate remaining .one ++
    List.replicate gap .blank ++ .mark :: table)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem count_zeros (used : Nat) (left rest : List Symbol) :
    steps machine ⟨.running 0, fromRight left (List.replicate used .zero ++ rest)⟩ used =
      ⟨.running 0, fromRight (List.replicate used .zero ++ left) rest⟩ := by
  simpa using scan_right machine 0 id (List.replicate used .zero) left rest
    (fun s hs => by simp only [List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; rfl)

private theorem seek_right (word left rest : List Symbol)
    (hword : ∀ s ∈ word, s ≠ .mark) :
    steps machine ⟨.running 1, fromRight left (word ++ rest)⟩ word.length =
      ⟨.running 1, fromRight (word.reverse ++ left) rest⟩ := by
  simpa using scan_right machine 1 id word left rest (by
    intro s hs
    have hm := hword s hs
    cases s <;> simp_all [machine])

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

/-- One complete iteration: decrement the on-tape count and skip one field.
    The count is in actual `steps machine`, including both shuttle scans. -/
theorem skip_field (used remaining gap value : Nat) (rest : List Symbol) (leftFrame : List Symbol := []) :
    steps machine ⟨.running 0, layout used (remaining + 1) gap (field value ++ rest) leftFrame⟩
      (2 * (used + remaining + gap + value + 3)) =
      ⟨.running 0, layout (used + 1) remaining (gap + value + 1) rest leftFrame⟩ := by
  let seekWord := List.replicate remaining Symbol.one ++
    List.replicate gap Symbol.blank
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
    (List.replicate (remaining + 1) .one ++
      (List.replicate gap .blank ++ .mark :: (field value ++ rest)))
  have h1 := step_right machine 0 .one .zero (.running 1)
    (List.replicate used .zero ++ (.mark :: leftFrame)) (seekWord ++ .mark :: (field value ++ rest)) rfl
  have hseek := seek_right seekWord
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
      2 * (used + remaining + gap + value + 3) := by
    simp [seekWord, backWord]
    omega
  rw [htime] at htotal
  have hgap : List.replicate gap Symbol.blank ++ Symbol.blank :: List.replicate value Symbol.blank =
      List.replicate (gap + value + 1) Symbol.blank := by
    rw [← List.replicate_succ, List.replicate_append_replicate]
    congr 1
  simpa [layout, backWord, seekWord, List.reverse_append, List.append_assoc, hgap] using htotal


def finishedTape (used gap : Nat) (table leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: (List.replicate gap .blank ++ List.replicate used .zero ++ .mark :: leftFrame)) table

/-- Count exhaustion accepts before inspecting the following field or list. -/
theorem finish (used gap : Nat) (table leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used 0 gap table leftFrame⟩ (used + gap + 1) =
      ⟨.halted .accept, finishedTape used gap table leftFrame⟩ := by
  let word := List.replicate used Symbol.zero ++ List.replicate gap Symbol.blank
  have hscan := scan_right machine 0 id word (.mark :: leftFrame) (.mark :: table) (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
      rfl
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
      rfl)
  simp only [List.map_id] at hscan
  have hhalt := step_right machine 0 .mark .mark (.halted .accept)
    (word.reverse ++ .mark :: leftFrame) table rfl
  simpa [layout, finishedTape, word, List.reverse_append, List.append_assoc] using
    chain (k := 1) hscan hhalt

def missingTape (used remaining gap value : Nat) (table leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate value .blank ++ .blank ::
    ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
      List.replicate (used + 1) .zero ++ .mark :: leftFrame)) table

/-- A blank or mark before the next unary terminator rejects at that cell. -/
theorem skip_missing (used remaining gap value : Nat) (stop : Symbol)
    (hstop : stop = .blank ∨ stop = .mark) (rest leftFrame : List Symbol) :
    steps machine ⟨.running machine.start,
      layout used (remaining + 1) gap (List.replicate value .one ++ stop :: rest) leftFrame⟩
      (used + remaining + gap + value + 3) =
      ⟨.halted .reject, missingTape used remaining gap value (stop :: rest) leftFrame⟩ := by
  let word := List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank
  let table := List.replicate value Symbol.one ++ stop :: rest
  have h0 := count_zeros used (.mark :: leftFrame)
    (List.replicate (remaining + 1) .one ++ (List.replicate gap .blank ++ .mark :: table))
  have h1 := step_right machine 0 .one .zero (.running 1)
    (List.replicate used .zero ++ .mark :: leftFrame) (word ++ .mark :: table) rfl
  have hseek := seek_right word (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
    (.mark :: table) (by intro s hs hm; subst s; simp [word] at hs)
  have hmark := step_right machine 1 .mark .blank (.running 2)
    (word.reverse ++ List.replicate (used + 1) .zero ++ .mark :: leftFrame) table rfl
  have herase := erase_ones value
    (.blank :: (word.reverse ++ List.replicate (used + 1) .zero ++ .mark :: leftFrame)) (stop :: rest)
  have hfirst : steps machine
      ⟨.running 0, layout used (remaining + 1) gap table leftFrame⟩ (used + 1) =
      ⟨.running 1, fromRight (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
        (word ++ .mark :: table)⟩ := by
    simp only [layout, List.append_assoc]
    apply chain h0 (k := 1)
    simpa [word, List.replicate_succ, List.append_assoc] using h1
  have hhalt : steps machine ⟨.running 2, missingTape used remaining gap value (stop :: rest) leftFrame⟩ 1 =
      ⟨.halted .reject, missingTape used remaining gap value (stop :: rest) leftFrame⟩ := by
    rcases hstop with rfl | rfl <;> rfl
  have hmid := chain (chain (k := 1) (chain hfirst hseek)
    (by simpa only [List.append_assoc] using hmark)) herase
  have htotal := chain hmid hhalt
  simpa [missingTape, table, word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

/-- Specification of the exact exit tape. This recursive definition describes
    the tape invariant; the execution bound below is for the four-state TM. -/
def resultTape (used count gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) : Tape :=
  match count with
  | 0 => finishedTape used gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  | remaining + 1 =>
      match PrefixCode.parseNat input with
      | none => missingTape used remaining gap input.length (.blank :: rightFrame) leftFrame
      | some (value, rest) => resultTape (used + 1) remaining (gap + value + 1) rest leftFrame rightFrame

theorem resultTape_keepsFrames (used count gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame (resultTape used count gap input leftFrame rightFrame) := by
  induction count generalizing used gap input with
  | zero =>
      refine ⟨.mark :: (List.replicate gap .blank ++ List.replicate used .zero),
        input.map bitToSymbol, ?_, ?_⟩
      · cases input <;> simp [resultTape, finishedTape, fromRight, List.append_assoc]
      · cases input <;> rfl
  | succ remaining ih =>
      cases h : PrefixCode.parseNat input with
      | none =>
          refine ⟨List.replicate input.length .blank ++ .blank ::
            ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
              List.replicate (used + 1) .zero), [], ?_, ?_⟩
          · simp [resultTape, h, missingTape, fromRight, List.append_assoc]
          · simp [resultTape, h, missingTape, fromRight]
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          simpa only [resultTape, h] using ih (used + 1) (gap + value + 1) rest

/-- Total traversal agrees with the functional parser of the declared number
    of unary fields. The fixed per-iteration budget also covers rejection. -/
theorem traverse_run (used count gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) (budget : Nat)
    (hb : 2 * (used + count + gap + input.length + 3) ≤ budget) :
    ∃ k, k ≤ (count + 1) * budget ∧
      steps machine ⟨.running machine.start,
        layout used count gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseItems PrefixCode.nat count input).isSome then .accept else .reject),
          resultTape used count gap input leftFrame rightFrame⟩ := by
  induction count generalizing used gap input with
  | zero =>
      exact ⟨used + gap + 1, by simpa using (show used + gap + 1 ≤ budget by omega),
        finish used gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
  | succ remaining ih =>
      cases h : PrefixCode.parseNat input with
      | none =>
          have hbits := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp h)
          simp only [List.map_replicate, bitToSymbol] at hbits
          have ht := skip_missing used remaining gap input.length .blank (Or.inl rfl) rightFrame leftFrame
          have hmul := Nat.mul_le_mul_right budget (show 1 ≤ remaining + 1 + 1 by omega)
          simp only [Nat.one_mul] at hmul
          refine ⟨used + remaining + gap + input.length + 3, by omega, ?_⟩
          simpa [PrefixCode.parseItems, PrefixCode.nat, h, resultTape, hbits] using ht
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input value rest h)
          simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
          have hinput : input.map bitToSymbol = field value ++ rest.map bitToSymbol := by
            rw [← PrefixCode.parseNat_reconstruct input value rest h, List.map_append]
            rw [UnaryLookup.field_bits]
          have hb' : 2 * (used + 1 + remaining + (gap + value + 1) + rest.length + 3) ≤ budget := by omega
          obtain ⟨k, hk, ht⟩ := ih (used + 1) (gap + value + 1) rest hb'
          have hstep : 2 * (used + remaining + gap + value + 3) ≤ budget := by omega
          have hparse : (PrefixCode.parseItems PrefixCode.nat (remaining + 1) input).isSome =
              (PrefixCode.parseItems PrefixCode.nat remaining rest).isSome := by
            change ((PrefixCode.parseNat input).bind (fun p =>
              (PrefixCode.parseItems PrefixCode.nat remaining p.2).bind (fun q =>
                some (p.1 :: q.1, q.2)))).isSome = _
            rw [h]
            change ((PrefixCode.parseItems PrefixCode.nat remaining rest).bind (fun q =>
              some (value :: q.1, q.2))).isSome = _
            cases PrefixCode.parseItems PrefixCode.nat remaining rest <;> rfl
          refine ⟨2 * (used + remaining + gap + value + 3) + k, ?_, ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]
            omega
          · rw [steps_add, hinput, List.append_assoc, show machine.start = (0 : Fin 4) from rfl,
              skip_field used remaining gap value
              (rest.map bitToSymbol ++ .blank :: rightFrame) leftFrame]
            simpa only [resultTape, h, hparse] using ht

theorem traverse_quadratic (count : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (count + input.length + 3) * (count + input.length + 3) ∧
      steps machine ⟨.running machine.start,
        layout 0 count 0 (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseItems PrefixCode.nat count input).isSome then .accept else .reject),
          resultTape 0 count 0 input leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := traverse_run 0 count 0 input leftFrame rightFrame
    (2 * (count + input.length + 3)) (by simp)
  refine ⟨k, Nat.le_trans hk ?_, ht⟩
  rw [Nat.mul_comm (count + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A successful traversal leaves the head on the exact unused suffix. The
    count is all zeros and the erased gap has precisely the payload length. -/
theorem resultTape_success (used count gap : Nat) (input : BitString)
    (values : List Nat) (suffix : BitString) (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.parseItems PrefixCode.nat count input = some (values, suffix)) :
    resultTape used count gap input leftFrame rightFrame =
      finishedTape (used + count) (gap + (PrefixCode.encodeItems PrefixCode.nat values).length)
        (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame := by
  induction count generalizing used gap input values with
  | zero =>
      cases Option.some.inj h
      rfl
  | succ remaining ih =>
      obtain ⟨⟨value, rest⟩, hn, htail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tail, rem⟩, ht, heq⟩ := Option.bind_eq_some_iff.mp htail
      cases Option.some.inj heq
      have hrec := ih (used + 1) (gap + value + 1) rest tail ht
      change PrefixCode.parseNat input = some (value, rest) at hn
      rw [resultTape, hn]
      simpa [PrefixCode.encodeItems, PrefixCode.nat, PrefixCode.encodeNat,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

end PNP.TM.CountedFields
