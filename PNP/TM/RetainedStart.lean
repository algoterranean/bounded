import PNP.PrefixCode
import PNP.TM.ReserveCopySpace

/-!
# Retain the start-state header before destructive validation

This fixed eleven-state machine copies the second unary header into fresh
space to the left of the raw input. Every input bit is restored, and success
returns to the first input cell. The retained field is bounded by marks.
Neither the numeric value nor a scratch-size bound is supplied to the machine.

This routine checks the two terminators, not `start < n` or the machine table.
The unchanged raw word remains available for the complete canonical parser.
-/

namespace PNP.TM.RetainedStart

open PNP.Strings SegmentScan

def machine : TM 11 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .zero => ⟨.running 3, .zero, .right⟩
    | 3, .one => ⟨.running 4, .blank, .left⟩
    | 4, .one | 4, .zero => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .one => ⟨.running 5, .one, .left⟩
    | 5, .blank => ⟨.running 6, .one, .right⟩
    | 6, .one => ⟨.running 6, .one, .right⟩
    | 6, .mark => ⟨.running 7, .mark, .right⟩
    | 7, .one | 7, .zero => ⟨.running 7, s, .right⟩
    | 7, .blank => ⟨.running 3, .one, .right⟩
    | 3, .zero => ⟨.running 8, .zero, .left⟩
    | 8, .one | 8, .zero => ⟨.running 8, s, .left⟩
    | 8, .mark => ⟨.running 9, .mark, .left⟩
    | 9, .one => ⟨.running 9, .one, .left⟩
    | 9, .blank => ⟨.running 10, .mark, .right⟩
    | 10, .one => ⟨.running 10, .one, .right⟩
    | 10, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def stateFrame (start : Nat) : List Symbol := List.replicate start .one ++ [.mark]

def outputTape (input : BitString) (start : Nat) : Tape :=
  fromRight (.mark :: stateFrame start) (input.map bitToSymbol)

def copyTape (before : BitString) (copied : Nat) (rest : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one) rest

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem bits_left (q : Fin 11) (before : BitString) (older later : List Symbol)
    (h : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps machine ⟨.running q, fromLeft ((before.map bitToSymbol).reverse ++ older) later⟩ before.length =
      ⟨.running q, fromLeft older (before.map bitToSymbol ++ later)⟩ := by
  simpa using scan_left machine q id (before.map bitToSymbol).reverse older later (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact h b)

private theorem ones_left (q : Fin 11) (count : Nat) (later : List Symbol)
    (h : machine.transition q .one = ⟨.running q, .one, .left⟩) :
    steps machine ⟨.running q, fromLeft (List.replicate count .one) later⟩ count =
      ⟨.running q, fromLeft [] (List.replicate count .one ++ later)⟩ := by
  simpa using scan_left machine q id (List.replicate count .one) [] later (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact h)

private theorem ones_right (q : Fin 11) (count : Nat) (older later : List Symbol)
    (h : machine.transition q .one = ⟨.running q, .one, .right⟩) :
    steps machine ⟨.running q, fromRight older (List.replicate count .one ++ later)⟩ count =
      ⟨.running q, fromRight (List.replicate count .one ++ older) later⟩ := by
  simpa using scan_right machine q id (List.replicate count .one) older later (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact h)

/-- One source bit is restored after extending the remote unary field. -/
theorem copy_one (before : BitString) (copied : Nat) (rest : List Symbol) :
    steps machine ⟨.running 3, copyTape before copied (.one :: rest)⟩
      (2 * before.length + 2 * copied + 5) =
      ⟨.running 3, copyTape (before ++ [true]) (copied + 1) rest⟩ := by
  let tail := before.map bitToSymbol ++ .blank :: rest
  have h0 := step_left machine 3 .one .blank (.running 4)
    ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one) rest rfl
  have h1 := bits_left 4 before (.mark :: List.replicate copied .one) (.blank :: rest) (by intro b; cases b <;> rfl)
  have h2 := step_fromLeft machine 4 .mark .mark (.running 5) (List.replicate copied .one) tail rfl
  have h3 := ones_left 5 copied (.mark :: tail) rfl
  have h4 := step_right machine 5 .blank .one (.running 6) []
    (List.replicate copied .one ++ .mark :: tail) rfl
  have h5 := ones_right 6 copied [.one] (.mark :: tail) rfl
  have h6 := step_right machine 6 .mark .mark (.running 7)
    (List.replicate copied .one ++ [.one]) tail rfl
  have h7 := scan_right machine 7 id (before.map bitToSymbol)
    (.mark :: (List.replicate copied .one ++ [.one])) (.blank :: rest) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h7
  have h8 := step_right machine 7 .blank .one (.running 3)
    ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate copied .one ++ [.one])) rest rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3)
    (k := 1) h4) h5) (k := 1) h6) h7) (k := 1) h8
  have htime : 1 + before.length + 1 + copied + 1 + copied + 1 + before.length + 1 =
      2 * before.length + 2 * copied + 5 := by omega
  rw [htime] at ht
  simpa [copyTape, List.replicate_succ', List.append_assoc, bitToSymbol] using ht

/-- Copy a whole unary field without consuming its following delimiter. -/
theorem copy_ones (before : BitString) (copied count : Nat) (rest : List Symbol) :
    steps machine ⟨.running 3, copyTape before copied (List.replicate count .one ++ rest)⟩
      (count * (2 * before.length + 2 * copied + 2 * count + 3)) =
      ⟨.running 3, copyTape (before ++ List.replicate count true) (copied + count) rest⟩ := by
  induction count generalizing before copied with
  | zero => simp [copyTape]
  | succ count ih =>
    have ht := chain (copy_one before copied (List.replicate count .one ++ rest))
      (ih (before ++ [true]) (copied + 1))
    have htime : 2 * before.length + 2 * copied + 5 +
        count * (2 * (before ++ [true]).length + 2 * (copied + 1) + 2 * count + 3) =
        (count + 1) * (2 * before.length + 2 * copied + 2 * (count + 1) + 3) := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    rw [htime] at ht
    simpa [List.replicate_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-- Close the new field and return to the unchanged input's first cell. -/
theorem finish (before : BitString) (copied : Nat) (rest : List Symbol) :
    steps machine ⟨.running 3, copyTape before copied (.zero :: rest)⟩
      (before.length + 2 * copied + 4) =
      ⟨.halted .accept, fromRight (.mark :: stateFrame copied)
        (before.map bitToSymbol ++ .zero :: rest)⟩ := by
  let tail := before.map bitToSymbol ++ .zero :: rest
  have h0 := step_left machine 3 .zero .zero (.running 8)
    ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one) rest rfl
  have h1 := bits_left 8 before (.mark :: List.replicate copied .one) (.zero :: rest) (by intro b; cases b <;> rfl)
  have h2 := step_fromLeft machine 8 .mark .mark (.running 9) (List.replicate copied .one) tail rfl
  have h3 := ones_left 9 copied (.mark :: tail) rfl
  have h4 := step_right machine 9 .blank .mark (.running 10) []
    (List.replicate copied .one ++ .mark :: tail) rfl
  have h5 := ones_right 10 copied [.mark] (.mark :: tail) rfl
  have h6 := step_right machine 10 .mark .mark (.halted .accept) (stateFrame copied) tail rfl
  have ht := chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3)
    (k := 1) h4) h5) (k := 1) h6
  have htime : 1 + before.length + 1 + copied + 1 + copied + 1 = before.length + 2 * copied + 4 := by omega
  rw [htime] at ht
  exact ht

theorem enter (n : Nat) (suffix : BitString) :
    steps machine (initConfig machine (PrefixCode.encodeNat n ++ suffix)) (n + 3) =
      ⟨.running 3, copyTape (PrefixCode.encodeNat n) 0 (suffix.map bitToSymbol)⟩ := by
  have hb : steps machine (initConfig machine (PrefixCode.encodeNat n ++ suffix)) 2 =
      ⟨.running 2, fromRight [.mark] ((PrefixCode.encodeNat n ++ suffix).map bitToSymbol)⟩ := by
    cases n <;> rfl
  have hs := ones_right 2 n [.mark] (.zero :: suffix.map bitToSymbol) rfl
  have hz := step_right machine 2 .zero .zero (.running 3) (List.replicate n .one ++ [.mark]) (suffix.map bitToSymbol) rfl
  have ht := chain (chain hb (by simpa [PrefixCode.encodeNat, bitToSymbol] using hs)) (k := 1) hz
  have he : 2 + n + 1 = n + 3 := by omega
  rw [he] at ht
  simpa [copyTape, PrefixCode.encodeNat, bitToSymbol, List.append_assoc] using ht

/-- Raw initialization: exact time and exact original input plus saved start. -/
theorem parsed_exact (n start : Nat) (suffix : BitString) :
    steps machine (initConfig machine (PrefixCode.encodeNat n ++ PrefixCode.encodeNat start ++ suffix))
      (start * (2 * n + 2 * start + 8) + 2 * n + 8) =
      ⟨.halted .accept, outputTape (PrefixCode.encodeNat n ++ PrefixCode.encodeNat start ++ suffix) start⟩ := by
  have hi := enter n (PrefixCode.encodeNat start ++ suffix)
  have hc := copy_ones (PrefixCode.encodeNat n) 0 start (.zero :: suffix.map bitToSymbol)
  have hf := finish (PrefixCode.encodeNat n ++ List.replicate start true) start (suffix.map bitToSymbol)
  simp only [Nat.zero_add] at hc
  have ht := chain (chain hi (by simpa [PrefixCode.encodeNat, bitToSymbol] using hc)) hf
  have htime : n + 3 + start * (2 * (PrefixCode.encodeNat n).length + 2 * 0 + 2 * start + 3) +
      (PrefixCode.encodeNat n ++ List.replicate start true).length + 2 * start + 4 =
      start * (2 * n + 2 * start + 8) + 2 * n + 8 := by
    simp only [List.length_append, List.length_replicate, PrefixCode.encodeNat_length, Nat.mul_add, Nat.mul_zero]
    omega
  have htime' : n + 3 + start * (2 * (PrefixCode.encodeNat n).length + 2 * 0 + 2 * start + 3) +
      ((PrefixCode.encodeNat n ++ List.replicate start true).length + 2 * start + 4) =
      start * (2 * n + 2 * start + 8) + 2 * n + 8 := by omega
  simp only [PrefixCode.encodeNat_length, Nat.mul_zero, Nat.add_zero] at htime'
  rw [htime'] at ht
  simpa [outputTape, PrefixCode.encodeNat, bitToSymbol, List.append_assoc] using ht

/-- No first terminator: reject with the raw word still intact. -/
theorem first_missing (input : BitString) (hp : PrefixCode.parseNat input = none) :
    steps machine (initConfig machine input) (input.length + 3) =
      ⟨.halted .reject, copyTape input 0 []⟩ := by
  have hb : steps machine (initConfig machine input) 2 =
      ⟨.running 2, fromRight [.mark] (input.map bitToSymbol)⟩ := by cases input <;> rfl
  have he := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp hp)
  simp only [List.map_replicate, bitToSymbol] at he
  have hs := ones_right 2 input.length [.mark] [] rfl
  have hz : steps machine ⟨.running 2, fromRight (List.replicate input.length .one ++ [.mark]) []⟩ 1 =
      ⟨.halted .reject, fromRight (List.replicate input.length .one ++ [.mark]) []⟩ := by rfl
  have ht := chain (chain hb (by simpa only [he, List.append_nil] using hs)) hz
  have htime : 2 + input.length + 1 = input.length + 3 := by omega
  rw [htime] at ht
  simpa [copyTape, he] using ht

/-- No second terminator: all copied source bits have already been restored. -/
theorem second_missing (n : Nat) (rest : BitString) (hp : PrefixCode.parseNat rest = none) :
    steps machine (initConfig machine (PrefixCode.encodeNat n ++ rest))
      (rest.length * (2 * n + 2 * rest.length + 5) + n + 4) =
      ⟨.halted .reject, copyTape (PrefixCode.encodeNat n ++ rest) rest.length []⟩ := by
  have he := (PrefixCode.parseNat_none_iff rest).mp hp
  have hi := enter n rest
  have hc := copy_ones (PrefixCode.encodeNat n) 0 rest.length []
  have hz : steps machine ⟨.running 3,
      copyTape (PrefixCode.encodeNat n ++ List.replicate rest.length true) rest.length []⟩ 1 =
      ⟨.halted .reject, copyTape (PrefixCode.encodeNat n ++ List.replicate rest.length true) rest.length []⟩ := by rfl
  simp only [Nat.zero_add] at hc
  have he' : rest.map bitToSymbol = List.replicate rest.length Symbol.one := by
    simpa only [List.map_replicate, bitToSymbol] using congrArg (List.map bitToSymbol) he
  have ht := chain (chain hi (by simpa only [he', List.append_nil] using hc)) hz
  have htime : n + 3 + rest.length * (2 * (PrefixCode.encodeNat n).length + 2 * 0 + 2 * rest.length + 3) + 1 =
      rest.length * (2 * n + 2 * rest.length + 5) + n + 4 := by
    simp only [PrefixCode.encodeNat_length, Nat.mul_zero, Nat.mul_add]; omega
  rw [htime] at ht
  rw [← he] at ht
  exact ht

def parse (input : BitString) : Option Nat := do
  let (_, rest) ← PrefixCode.parseNat input
  let (start, _) ← PrefixCode.parseNat rest
  pure start

def resultTape (input : BitString) : Tape :=
  match PrefixCode.parseNat input with
  | none => copyTape input 0 []
  | some (_, rest) => match PrefixCode.parseNat rest with
    | none => copyTape input rest.length []
    | some (start, _) => outputTape input start

theorem time_bound (n start size : Nat) (h : n + start ≤ size) :
    start * (2 * n + 2 * start + 8) + 2 * n + 8 ≤ 8 * (size + 2) * (size + 2) := by
  have hm := Nat.mul_le_mul (show start ≤ size + 2 by omega)
    (show 2 * n + 2 * start + 8 ≤ 4 * (size + 2) by omega)
  have hl := Nat.mul_le_mul_left (4 * (size + 2)) (show 1 ≤ size + 2 by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm] at hm hl ⊢
  simp only [← Nat.mul_assoc] at hm hl ⊢
  omega

/-- Every raw binary input halts within a quadratic bound, on either exit. -/
theorem run (input : BitString) :
    ∃ k, k ≤ 8 * (input.length + 2) * (input.length + 2) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (parse input).isSome then .accept else .reject), resultTape input⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
    refine ⟨input.length + 3, ?_, by simpa [parse, resultTape, hp] using first_missing input hp⟩
    have hb := time_bound input.length 0 input.length (by omega)
    simp only [Nat.zero_mul] at hb; omega
  | some value =>
    obtain ⟨n, rest⟩ := value
    have he := PrefixCode.parseNat_reconstruct input n rest hp
    have hl := congrArg List.length he
    simp only [List.length_append, PrefixCode.encodeNat_length] at hl
    cases hq : PrefixCode.parseNat rest with
    | none =>
      have ht := second_missing n rest hq
      rw [he] at ht
      have hb := time_bound n rest.length input.length (by omega)
      have hm := Nat.mul_le_mul_left rest.length (show 2 * n + 2 * rest.length + 5 ≤ 2 * n + 2 * rest.length + 8 by omega)
      exact ⟨rest.length * (2 * n + 2 * rest.length + 5) + n + 4,
        by omega, by simpa [parse, resultTape, hp, hq] using ht⟩
    | some value =>
      obtain ⟨start, suffix⟩ := value
      have he' := PrefixCode.parseNat_reconstruct rest start suffix hq
      have hl' := congrArg List.length he'
      simp only [List.length_append, PrefixCode.encodeNat_length] at hl'
      have ht := parsed_exact n start suffix
      rw [List.append_assoc, he', he] at ht
      exact ⟨_, time_bound n start input.length (by omega), by simpa [parse, resultTape, hp, hq] using ht⟩

end PNP.TM.RetainedStart
