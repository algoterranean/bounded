import PNP.TM.RetainedStart

/-! Retain the start header on an already bracketed input, with arbitrary
protected data after its right delimiter. Missing headers reject at that
delimiter, so a following certificate cannot finish a truncated header. -/

namespace PNP.TM.FramedStart

open PNP.Strings SegmentScan

def machine : TM 11 := { RetainedStart.machine with start := 2 }
def inputTape (input : BitString) (later : List Symbol) : Tape :=
  fromRight [.mark] (input.map bitToSymbol ++ .mark :: later)
def outputTape (input : BitString) (start : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: RetainedStart.stateFrame start) (input.map bitToSymbol ++ .mark :: later)

theorem steps_eq (c : Config 11) (k : Nat) : steps machine c k = steps RetainedStart.machine c k := by
  have hs (c : Config 11) : step machine c = step RetainedStart.machine c := by cases c.state <;> rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, steps_succ, ih, hs]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem enter (n : Nat) (rest : List Symbol) :
    steps RetainedStart.machine ⟨.running 2, fromRight [.mark] (List.replicate n .one ++ .zero :: rest)⟩ (n + 1) =
      ⟨.running 3, RetainedStart.copyTape (PrefixCode.encodeNat n) 0 rest⟩ := by
  have h0 := scan_right RetainedStart.machine 2 id (List.replicate n .one) [.mark] (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_right RetainedStart.machine 2 .zero .zero (.running 3) (List.replicate n .one ++ [.mark]) rest rfl
  simpa [RetainedStart.copyTape, PrefixCode.encodeNat, bitToSymbol, List.reverse_append,
    List.reverse_cons, List.append_assoc] using chain h0 (j := 1) h1

theorem parsed_exact (n start : Nat) (suffix : BitString) (later : List Symbol) :
    steps machine ⟨.running machine.start, inputTape (PrefixCode.encodeNat n ++ PrefixCode.encodeNat start ++ suffix) later⟩
      (start * (2 * n + 2 * start + 8) + 2 * n + 6) =
        ⟨.halted .accept, outputTape (PrefixCode.encodeNat n ++ PrefixCode.encodeNat start ++ suffix) start later⟩ := by
  let R := suffix.map bitToSymbol ++ .mark :: later
  have h0 := enter n (List.replicate start .one ++ .zero :: R)
  have h1 := RetainedStart.copy_ones (PrefixCode.encodeNat n) 0 start (.zero :: R)
  simp only [Nat.zero_add] at h1
  have h2 := RetainedStart.finish (PrefixCode.encodeNat n ++ List.replicate start true) start R
  have ht := chain (chain h0 h1) h2
  have htime : n + 1 + start * (2 * (PrefixCode.encodeNat n).length + 2 * 0 + 2 * start + 3) +
      ((PrefixCode.encodeNat n ++ List.replicate start true).length + 2 * start + 4) =
      start * (2 * n + 2 * start + 8) + 2 * n + 6 := by
    simp only [PrefixCode.encodeNat_length, List.length_append, List.length_replicate, Nat.mul_add, Nat.mul_zero]; omega
  rw [htime] at ht
  rw [steps_eq]
  simpa [machine, inputTape, outputTape, PrefixCode.encodeNat, bitToSymbol, R, List.append_assoc] using ht

theorem first_missing (input : BitString) (later : List Symbol) (hp : PrefixCode.parseNat input = none) :
    steps machine ⟨.running machine.start, inputTape input later⟩ (input.length + 1) =
      ⟨.halted .reject, RetainedStart.copyTape input 0 (.mark :: later)⟩ := by
  have he := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp hp)
  simp only [List.map_replicate, bitToSymbol] at he
  have h0 := scan_right RetainedStart.machine 2 id (List.replicate input.length .one) [.mark] (.mark :: later) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 : steps RetainedStart.machine ⟨.running 2, fromRight (List.replicate input.length .one ++ [.mark]) (.mark :: later)⟩ 1 =
      ⟨.halted .reject, fromRight (List.replicate input.length .one ++ [.mark]) (.mark :: later)⟩ := rfl
  rw [steps_eq]
  simpa [machine, inputTape, RetainedStart.copyTape, he] using chain h0 h1

theorem second_missing (n : Nat) (rest : BitString) (later : List Symbol) (hp : PrefixCode.parseNat rest = none) :
    steps machine ⟨.running machine.start, inputTape (PrefixCode.encodeNat n ++ rest) later⟩
      (rest.length * (2 * n + 2 * rest.length + 5) + n + 2) =
        ⟨.halted .reject, RetainedStart.copyTape (PrefixCode.encodeNat n ++ rest) rest.length (.mark :: later)⟩ := by
  have he := (PrefixCode.parseNat_none_iff rest).mp hp
  have h0 := enter n (List.replicate rest.length .one ++ .mark :: later)
  have h1 := RetainedStart.copy_ones (PrefixCode.encodeNat n) 0 rest.length (.mark :: later)
  have h2 : steps RetainedStart.machine ⟨.running 3,
      RetainedStart.copyTape (PrefixCode.encodeNat n ++ List.replicate rest.length true) rest.length (.mark :: later)⟩ 1 =
      ⟨.halted .reject, RetainedStart.copyTape (PrefixCode.encodeNat n ++ List.replicate rest.length true) rest.length (.mark :: later)⟩ := rfl
  simp only [Nat.zero_add] at h1
  have ht := chain (chain h0 h1) h2
  have htime : n + 1 + rest.length * (2 * (PrefixCode.encodeNat n).length + 2 * 0 + 2 * rest.length + 3) + 1 =
      rest.length * (2 * n + 2 * rest.length + 5) + n + 2 := by
    simp only [PrefixCode.encodeNat_length, Nat.mul_zero, Nat.mul_add]; omega
  rw [htime] at ht
  rw [steps_eq]
  have hb : rest.map bitToSymbol = List.replicate rest.length Symbol.one := by
    simpa only [List.map_replicate, bitToSymbol] using congrArg (List.map bitToSymbol) he
  rw [← he] at ht
  simpa [machine, inputTape, hb, PrefixCode.encodeNat, bitToSymbol] using ht

def resultTape (input : BitString) (later : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => RetainedStart.copyTape input 0 (.mark :: later)
  | some (_, rest) => match PrefixCode.parseNat rest with
    | none => RetainedStart.copyTape input rest.length (.mark :: later)
    | some (start, _) => outputTape input start later

theorem result_success (input : BitString) (later : List Symbol) (start : Nat)
    (hp : RetainedStart.parse input = some start) : resultTape input later = outputTape input start later := by
  obtain ⟨⟨n, rest⟩, hn, ht⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨q, suffix⟩, hq, he⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj he
  simp only [resultTape, hn, hq]

/-- Every binary instance is handled without borrowing a terminator from
the certificate, whose symbols after the mark are arbitrary. -/
theorem run (input : BitString) (later : List Symbol) :
    ∃ k, k ≤ 8 * (input.length + 2) * (input.length + 2) ∧
      steps machine ⟨.running machine.start, inputTape input later⟩ k =
        ⟨.halted (if (RetainedStart.parse input).isSome then .accept else .reject), resultTape input later⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
    have hb := RetainedStart.time_bound input.length 0 input.length (by omega)
    simp only [Nat.zero_mul] at hb
    exact ⟨input.length + 1, by omega, by simpa [RetainedStart.parse, resultTape, hp] using first_missing input later hp⟩
  | some value =>
    obtain ⟨n, rest⟩ := value
    have he := PrefixCode.parseNat_reconstruct input n rest hp
    have hl := congrArg List.length he
    simp only [List.length_append, PrefixCode.encodeNat_length] at hl
    cases hq : PrefixCode.parseNat rest with
    | none =>
      have ht := second_missing n rest later hq
      rw [he] at ht
      have hb := RetainedStart.time_bound n rest.length input.length (by omega)
      have hm := Nat.mul_le_mul_left rest.length (show 2 * n + 2 * rest.length + 5 ≤ 2 * n + 2 * rest.length + 8 by omega)
      exact ⟨rest.length * (2 * n + 2 * rest.length + 5) + n + 2,
        by omega, by simpa [RetainedStart.parse, resultTape, hp, hq] using ht⟩
    | some value =>
      obtain ⟨start, suffix⟩ := value
      have he' := PrefixCode.parseNat_reconstruct rest start suffix hq
      have hl' := congrArg List.length he'
      simp only [List.length_append, PrefixCode.encodeNat_length] at hl'
      have ht := parsed_exact n start suffix later
      rw [List.append_assoc, he', he] at ht
      have hb := RetainedStart.time_bound n start input.length (by omega)
      exact ⟨start * (2 * n + 2 * start + 8) + 2 * n + 6,
        by omega, by simpa [RetainedStart.parse, resultTape, hp, hq] using ht⟩

end PNP.TM.FramedStart
