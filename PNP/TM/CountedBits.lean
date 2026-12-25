import PNP.TM.UnaryLookupFrames

/-! Consume a declared number of binary bits and retain them in the counter's
former cells. Two moving marks separate saved bits, remaining permissions,
the erased gap, and the unread suffix. No saved bit is scanned as a counter. -/

namespace PNP.TM.CountedBits

open PNP.Strings SegmentScan

def carryState : Bool → Fin 8
  | false => 3
  | true => 4

def machine : TM 8 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .mark, .right⟩
    | 0, .blank => ⟨.running 0, .blank, .right⟩
    | 0, .mark => ⟨.halted .accept, .mark, .right⟩
    | 1, .one | 1, .blank => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 2, .zero => ⟨.running 3, .mark, .left⟩
    | 2, .one => ⟨.running 4, .mark, .left⟩
    | 3, .one | 3, .blank => ⟨.running 3, s, .left⟩
    | 4, .one | 4, .blank => ⟨.running 4, s, .left⟩
    | 3, .mark => ⟨.running 5, .mark, .left⟩
    | 4, .mark => ⟨.running 6, .mark, .left⟩
    | 5, .mark => ⟨.running 7, .zero, .right⟩
    | 6, .mark => ⟨.running 7, .one, .right⟩
    | 7, .mark => ⟨.running 0, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

/-- `saved` is in zipper order, so it is the reverse of the consumed prefix. -/
def layout (saved : BitString) (remaining gap : Nat) (input older : List Symbol) : Tape :=
  fromRight (.mark :: (saved.map bitToSymbol ++ .mark :: older))
    (List.replicate remaining .one ++ List.replicate gap .blank ++ .mark :: input)

def finishedTape (saved : BitString) (gap : Nat) (input older : List Symbol) : Tape :=
  fromRight (.mark :: (List.replicate gap .blank ++ .mark :: (saved.map bitToSymbol ++ .mark :: older))) input

def missingTape (saved : BitString) (remaining gap : Nat) (input older : List Symbol) : Tape :=
  fromRight (.blank :: ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
    .mark :: .mark :: (saved.map bitToSymbol ++ .mark :: older))) input

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem consume_exact (saved : BitString) (remaining gap : Nat) (bit : Bool) (rest older : List Symbol) :
    steps machine ⟨.running machine.start, layout saved (remaining + 1) gap (bitToSymbol bit :: rest) older⟩
      (2 * (remaining + gap) + 7) =
      ⟨.running machine.start, layout (bit :: saved) remaining (gap + 1) rest older⟩ := by
  let word := List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank
  let left := .mark :: .mark :: (saved.map bitToSymbol ++ .mark :: older)
  have h0 := step_right machine 0 .one .mark (.running 1)
    (.mark :: (saved.map bitToSymbol ++ .mark :: older)) (word ++ .mark :: bitToSymbol bit :: rest) rfl
  have h1 := scan_right machine 1 id word left (.mark :: bitToSymbol bit :: rest) (by
    intro s hs; rcases List.mem_append.mp hs with hs | hs <;>
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have h2 := step_right machine 1 .mark .blank (.running 2) (word.reverse ++ left) (bitToSymbol bit :: rest) rfl
  have h3 := step_left machine 2 (bitToSymbol bit) .mark (.running (carryState bit))
    (.blank :: (word.reverse ++ left)) rest (by cases bit <;> rfl)
  have h4 := scan_left machine (carryState bit) id (.blank :: word.reverse) left (.mark :: rest) (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · cases bit <;> rfl
    · have hm := List.mem_reverse.mp hs
      rcases List.mem_append.mp hm with hm | hm <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hm <;> cases bit <;> rfl)
  have h5 : steps machine ⟨.running (carryState bit), fromLeft left ((.blank :: word.reverse).reverse ++ .mark :: rest)⟩ 3 =
      ⟨.running 0, layout (bit :: saved) remaining (gap + 1) rest older⟩ := by
    have hg : word ++ [.blank] = List.replicate remaining Symbol.one ++ List.replicate (gap + 1) Symbol.blank := by
      simp only [word, List.append_assoc, List.replicate_succ']
    simp only [List.reverse_cons, List.reverse_reverse, hg]
    cases bit <;> cases remaining <;> cases gap <;> rfl
  have hf : steps machine ⟨.running machine.start, layout saved (remaining + 1) gap (bitToSymbol bit :: rest) older⟩ 1 =
      ⟨.running 1, fromRight left (word ++ .mark :: bitToSymbol bit :: rest)⟩ := by
    simpa only [layout, word, left, List.replicate_succ, List.cons_append, List.append_assoc] using h0
  have ht := chain (chain (chain (chain hf (by simpa only [List.map_id] using h1))
    (k := 1) h2) (k := 1) h3) (by simpa only [List.map_id] using h4)
  have hu := chain ht h5
  have hc : 1 + word.length + 1 + 1 + (.blank :: word.reverse).length + 3 = 2 * (remaining + gap) + 7 := by
    simp [word]; omega
  rwa [hc] at hu

theorem finish_exact (saved : BitString) (gap : Nat) (input older : List Symbol) :
    steps machine ⟨.running machine.start, layout saved 0 gap input older⟩ (gap + 1) =
      ⟨.halted .accept, finishedTape saved gap input older⟩ := by
  have hs := scan_right machine 0 id (List.replicate gap .blank)
    (.mark :: (saved.map bitToSymbol ++ .mark :: older)) (.mark :: input) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have ht := step_right machine 0 .mark .mark (.halted .accept)
    (List.replicate gap .blank ++ .mark :: (saved.map bitToSymbol ++ .mark :: older)) input rfl
  simp only [List.map_id, List.reverse_replicate] at hs
  simpa only [layout, List.replicate_zero, List.nil_append, List.length_replicate, List.map_id,
    List.reverse_replicate, finishedTape] using chain hs (k := 1) ht

theorem missing_exact (saved : BitString) (remaining gap : Nat) (stop : Symbol)
    (hstop : stop = .blank ∨ stop = .mark) (rest older : List Symbol) :
    steps machine ⟨.running machine.start, layout saved (remaining + 1) gap (stop :: rest) older⟩
      (remaining + gap + 3) = ⟨.halted .reject, missingTape saved remaining gap (stop :: rest) older⟩ := by
  let word := List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank
  let left := .mark :: .mark :: (saved.map bitToSymbol ++ .mark :: older)
  have h0 := step_right machine 0 .one .mark (.running 1)
    (.mark :: (saved.map bitToSymbol ++ .mark :: older)) (word ++ .mark :: stop :: rest) rfl
  have h1 := scan_right machine 1 id word left (.mark :: stop :: rest) (by
    intro s hs; rcases List.mem_append.mp hs with hs | hs <;>
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have h2 := step_right machine 1 .mark .blank (.running 2) (word.reverse ++ left) (stop :: rest) rfl
  have h3 : steps machine ⟨.running 2, missingTape saved remaining gap (stop :: rest) older⟩ 1 =
      ⟨.halted .reject, missingTape saved remaining gap (stop :: rest) older⟩ := by
    rcases hstop with rfl | rfl <;> rfl
  have hf : steps machine ⟨.running machine.start, layout saved (remaining + 1) gap (stop :: rest) older⟩ 1 =
      ⟨.running 1, fromRight left (word ++ .mark :: stop :: rest)⟩ := by
    simpa only [layout, word, left, List.replicate_succ, List.cons_append, List.append_assoc] using h0
  have ht := chain (chain (chain hf (by simpa only [List.map_id] using h1)) (k := 1) h2) h3
  have hc : 1 + word.length + 1 + 1 = remaining + gap + 3 := by simp [word]; omega
  rwa [hc] at ht

def resultTape (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol) : Tape :=
  match count, input with
  | 0, input => finishedTape saved gap (input.map bitToSymbol ++ .blank :: rightFrame) older
  | remaining + 1, [] => missingTape saved remaining gap (.blank :: rightFrame) older
  | remaining + 1, bit :: rest => resultTape (bit :: saved) remaining (gap + 1) rest older rightFrame

theorem run (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol) :
    ∃ k, k ≤ (count + 1) * (2 * (count + gap) + 7) ∧
      steps machine ⟨.running machine.start, layout saved count gap (input.map bitToSymbol ++ .blank :: rightFrame) older⟩ k =
        ⟨.halted (if count ≤ input.length then .accept else .reject), resultTape saved count gap input older rightFrame⟩ := by
  induction count generalizing saved gap input with
  | zero => exact ⟨gap + 1, by omega, by simpa only [Nat.zero_le, ↓reduceIte, resultTape] using finish_exact saved gap (input.map bitToSymbol ++ .blank :: rightFrame) older⟩
  | succ remaining ih =>
      cases input with
      | nil =>
          have hm := Nat.mul_le_mul_right (2 * (remaining + 1 + gap) + 7) (show 1 ≤ remaining + 1 + 1 by omega)
          simp only [Nat.one_mul] at hm
          exact ⟨remaining + gap + 3, by omega, missing_exact saved remaining gap .blank (Or.inl rfl) rightFrame older⟩
      | cons bit rest =>
          obtain ⟨j, hj, ht⟩ := ih (bit :: saved) (gap + 1) rest
          have hf := consume_exact saved remaining gap bit (rest.map bitToSymbol ++ .blank :: rightFrame) older
          have hrun := chain hf ht
          refine ⟨2 * (remaining + gap) + 7 + j, ?_, ?_⟩
          · have heq : remaining + (gap + 1) = remaining + 1 + gap := by omega
            rw [heq] at hj
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · simpa only [List.map_cons, List.cons_append, List.length_cons, Nat.add_le_add_iff_right,
              resultTape] using hrun

theorem run_quadratic (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (count + gap + 4) * (count + gap + 4) ∧
      steps machine ⟨.running machine.start, layout saved count gap (input.map bitToSymbol ++ .blank :: rightFrame) older⟩ k =
        ⟨.halted (if count ≤ input.length then .accept else .reject), resultTape saved count gap input older rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := run saved count gap input older rightFrame
  have hm := Nat.mul_le_mul (show count + 1 ≤ count + gap + 4 by omega)
    (show 2 * (count + gap) + 7 ≤ 2 * (count + gap + 4) by omega)
  refine ⟨k, Nat.le_trans hk ?_, ht⟩
  simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hm

theorem result_success (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol)
    (h : count ≤ input.length) :
    resultTape saved count gap input older rightFrame =
      finishedTape ((input.take count).reverse ++ saved) (gap + count)
        ((input.drop count).map bitToSymbol ++ .blank :: rightFrame) older := by
  induction count generalizing saved gap input with
  | zero => simp [resultTape]
  | succ count ih =>
      cases input with
      | nil => simp at h
      | cons bit rest =>
          have ht := ih (bit :: saved) (gap + 1) rest (by simpa using h)
          simpa [resultTape, List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht

theorem result_keepsFrames (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames older rightFrame (resultTape saved count gap input older rightFrame) := by
  induction count generalizing saved gap input with
  | zero =>
      refine ⟨.mark :: (List.replicate gap .blank ++ .mark :: saved.map bitToSymbol), input.map bitToSymbol, ?_, ?_⟩
      · cases input <;> simp [resultTape, finishedTape, fromRight, List.append_assoc]
      · cases input <;> rfl
  | succ count ih =>
      cases input with
      | nil =>
          refine ⟨.blank :: ((List.replicate count Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
            .mark :: .mark :: saved.map bitToSymbol), [], ?_, rfl⟩
          simp [resultTape, missingTape, fromRight, List.append_assoc]
      | cons bit rest => exact ih (bit :: saved) (gap + 1) rest

theorem result_span (saved : BitString) (count gap : Nat) (input : BitString) (older rightFrame : List Symbol) :
    tapeSpan (resultTape saved count gap input older rightFrame) =
      saved.length + count + gap + input.length + older.length + rightFrame.length + 4 := by
  induction count generalizing saved gap input with
  | zero => cases input <;> simp [resultTape, finishedTape, fromRight, tapeSpan] <;> omega
  | succ count ih =>
      cases input with
      | nil => simp [resultTape, missingTape, fromRight, tapeSpan]; omega
      | cons bit rest => have h := ih (bit :: saved) (gap + 1) rest; simp only [resultTape, List.length_cons] at h ⊢; omega

end PNP.TM.CountedBits
