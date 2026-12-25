import PNP.PrefixCode
import PNP.TM.SegmentScan
import PNP.TM.Transducer

/-!
# Unary header parsing on the working tape

The two-state machine reads `one^count zero`, changes the zero to a blank,
and returns to the cell following the left anchor. A preceding region of
ones and blanks is preserved, so a prepared index counter can precede the
header. The returned layout then feeds the strict index guard directly.

An absent terminator (blank or mark after the ones) rejects at that cell.
Neither success nor rejection changes the payload or the protected frames.
This parses one number; it does not validate the number of payload items.
-/

namespace PNP.TM.UnaryHeader

open PNP.Strings SegmentScan

/-- Choose the new header delimiter. The returning scan starts to its left,
    so this symbol can also be a cursor mark for counted traversal. -/
def machineWithSeparator (separator : Symbol) : TM 2 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .one => ⟨.running 0, .one, .right⟩
    | 0, .zero => ⟨.running 1, separator, .left⟩
    | 1, .one | 1, .blank => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def machine : TM 2 := machineWithSeparator .blank

/-- The preceding region can contain counters and blank separators. -/
def ValidLead (lead : List Symbol) : Prop := ∀ s ∈ lead, s = .one ∨ s = .blank

def inputTape (lead : List Symbol) (input : BitString)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (lead.reverse ++ .mark :: leftFrame)
    (input.map bitToSymbol ++ .blank :: rightFrame)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_ones (separator : Symbol) (count : Nat) (left rest : List Symbol) :
    steps (machineWithSeparator separator) ⟨.running 0, fromRight left (List.replicate count .one ++ rest)⟩ count =
      ⟨.running 0, fromRight (List.replicate count .one ++ left) rest⟩ := by
  simpa using scan_right (machineWithSeparator separator) 0 id (List.replicate count .one) left rest (by
    intro s hs
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    rfl)

/-- Exact parsing with arbitrary payload and protected left frame. -/
theorem parse_exact_with_separator (separator : Symbol) (lead : List Symbol) (hLead : ValidLead lead)
    (count : Nat) (suffix leftFrame : List Symbol) :
    steps (machineWithSeparator separator)
      ⟨.running (machineWithSeparator separator).start, fromRight (lead.reverse ++ .mark :: leftFrame)
        (List.replicate count .one ++ .zero :: suffix)⟩
      (2 * count + lead.length + 2) =
      ⟨.halted .accept, fromRight (.mark :: leftFrame)
        (lead ++ List.replicate count .one ++ separator :: suffix)⟩ := by
  let word := List.replicate count Symbol.one ++ lead.reverse
  have hscan := scan_ones separator count (lead.reverse ++ .mark :: leftFrame) (.zero :: suffix)
  have hsep := step_left (machineWithSeparator separator) 0 .zero separator (.running 1)
    (word ++ .mark :: leftFrame) suffix rfl
  have hback := scan_left (machineWithSeparator separator) 1 id word (.mark :: leftFrame) (separator :: suffix) (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
      rfl
    · rcases hLead s (List.mem_reverse.mp hs) with rfl | rfl <;> rfl)
  simp only [List.map_id] at hback
  have hhome := step_right (machineWithSeparator separator) 1 .mark .mark (.halted .accept) leftFrame
    (word.reverse ++ separator :: suffix) rfl
  have hforward : steps (machineWithSeparator separator)
      ⟨.running 0, fromRight (lead.reverse ++ .mark :: leftFrame)
        (List.replicate count .one ++ .zero :: suffix)⟩ (count + 1) =
      ⟨.running 1, fromLeft (word ++ .mark :: leftFrame) (separator :: suffix)⟩ := by
    apply chain hscan (k := 1)
    simpa only [word, List.append_assoc] using hsep
  have htotal := chain hforward (chain (k := 1) hback hhome)
  have htime : count + 1 + (word.length + 1) = 2 * count + lead.length + 2 := by
    simp only [word, List.length_append, List.length_replicate, List.length_reverse]
    omega
  rw [htime] at htotal
  simpa only [word, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
    List.append_assoc] using htotal

/-- The original blank-delimiter parser is the default specialization. -/
theorem parse_exact (lead : List Symbol) (hLead : ValidLead lead)
    (count : Nat) (suffix leftFrame : List Symbol) :
    steps machine
      ⟨.running machine.start, fromRight (lead.reverse ++ .mark :: leftFrame)
        (List.replicate count .one ++ .zero :: suffix)⟩
      (2 * count + lead.length + 2) =
      ⟨.halted .accept, fromRight (.mark :: leftFrame)
        (lead ++ List.replicate count .one ++ .blank :: suffix)⟩ :=
  parse_exact_with_separator .blank lead hLead count suffix leftFrame

/-- An unterminated header rejects without changing either side of the tape. -/
theorem reject_exact_with_separator (separator : Symbol)
    (count : Nat) (left rest : List Symbol) (stop : Symbol)
    (hstop : stop = .blank ∨ stop = .mark) :
    steps (machineWithSeparator separator) ⟨.running (machineWithSeparator separator).start,
      fromRight left (List.replicate count .one ++ stop :: rest)⟩ (count + 1) =
      ⟨.halted .reject, fromRight (List.replicate count .one ++ left) (stop :: rest)⟩ := by
  have hscan := scan_ones separator count left (stop :: rest)
  apply chain hscan (k := 1)
  rcases hstop with rfl | rfl <;> rfl

theorem reject_exact (count : Nat) (left rest : List Symbol) (stop : Symbol)
    (hstop : stop = .blank ∨ stop = .mark) :
    steps machine ⟨.running machine.start,
      fromRight left (List.replicate count .one ++ stop :: rest)⟩ (count + 1) =
      ⟨.halted .reject, fromRight (List.replicate count .one ++ left) (stop :: rest)⟩ :=
  reject_exact_with_separator .blank count left rest stop hstop

/-- Successful functional parsing agrees with the actual tape routine. -/
theorem parse_run (lead : List Symbol) (hLead : ValidLead lead)
    (input suffix : BitString) (count : Nat) (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.parseNat input = some (count, suffix)) :
    steps machine ⟨.running machine.start, inputTape lead input leftFrame rightFrame⟩
      (2 * count + lead.length + 2) =
      ⟨.halted .accept, fromRight (.mark :: leftFrame)
        (lead ++ List.replicate count .one ++ .blank ::
          (suffix.map bitToSymbol ++ .blank :: rightFrame))⟩ := by
  have hbits := PrefixCode.parseNat_reconstruct input count suffix h
  rw [← hbits, inputTape]
  simpa [PrefixCode.encodeNat, List.map_append, List.map_replicate, bitToSymbol,
    List.append_assoc] using
    parse_exact lead hLead count (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame

/-- Functional parse failure is exactly the missing-terminator machine case. -/
theorem reject_run (lead : List Symbol) (input : BitString)
    (leftFrame rightFrame : List Symbol) (h : PrefixCode.parseNat input = none) :
    steps machine ⟨.running machine.start, inputTape lead input leftFrame rightFrame⟩
      (input.length + 1) =
      ⟨.halted .reject, fromRight
        ((input.map bitToSymbol).reverse ++ lead.reverse ++ .mark :: leftFrame)
        (.blank :: rightFrame)⟩ := by
  have hbits := (PrefixCode.parseNat_none_iff input).mp h
  have hsymbols : input.map bitToSymbol = List.replicate input.length Symbol.one := by
    simpa only [List.map_replicate, bitToSymbol] using congrArg (List.map bitToSymbol) hbits
  simpa [inputTape, hsymbols, List.append_assoc] using
    reject_exact input.length (lead.reverse ++ .mark :: leftFrame) rightFrame .blank (Or.inl rfl)

def resultTape (lead : List Symbol) (input : BitString)
    (leftFrame rightFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | some (count, suffix) => fromRight (.mark :: leftFrame)
      (lead ++ List.replicate count .one ++ .blank ::
        (suffix.map bitToSymbol ++ .blank :: rightFrame))
  | none => fromRight
      ((input.map bitToSymbol).reverse ++ lead.reverse ++ .mark :: leftFrame)
      (.blank :: rightFrame)

/-- Both outcomes preserve the exact original left frame behind its anchor. -/
theorem resultTape_left (lead : List Symbol) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    ∃ before, (resultTape lead input leftFrame rightFrame).left = before ++ .mark :: leftFrame := by
  have hleft (left right : List Symbol) : (fromRight left right).left = left := by
    cases right <;> rfl
  cases h : PrefixCode.parseNat input with
  | none =>
      exact ⟨(input.map bitToSymbol).reverse ++ lead.reverse,
        by simp [resultTape, h, hleft, List.append_assoc]⟩
  | some result =>
      obtain ⟨count, suffix⟩ := result
      exact ⟨[], by simp [resultTape, h, hleft]⟩

/-- Total, linear-time header recognition, with the exact tape on both exits. -/
theorem parse_linear (lead : List Symbol) (hLead : ValidLead lead)
    (input : BitString) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * input.length + lead.length + 2 ∧
      steps machine ⟨.running machine.start, inputTape lead input leftFrame rightFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject),
          resultTape lead input leftFrame rightFrame⟩ := by
  cases h : PrefixCode.parseNat input with
  | none =>
      exact ⟨input.length + 1, by omega,
        by simpa only [resultTape, h] using reject_run lead input leftFrame rightFrame h⟩
  | some result =>
      obtain ⟨count, suffix⟩ := result
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix h)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      exact ⟨2 * count + lead.length + 2, by omega,
        by simpa only [resultTape, h] using
          parse_run lead hLead input suffix count leftFrame rightFrame h⟩

end PNP.TM.UnaryHeader
