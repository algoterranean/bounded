import PNP.Complexity.CertificateStream

/-! Specification of a bounded index load. A successful load removes one
terminated unary block, pads its vacated cells with ones, and returns the
accumulated index. End and overflow reject a running-state loading phase. -/

namespace PNP.Complexity.CertificateIndex

open PNP.Strings PNP.TM UniversalBoundedNP CertificateStream

def load (limit pending : Nat) (word : BitString) : Option (Nat × BitString) := do
  let (index, rest) ← PrefixCode.parseNat word
  if pending + index < limit then
    some (pending + index, rest ++ List.replicate (index + 1) true)
  else none

theorem overflow (limit pending : Nat) (word : BitString) (h : limit ≤ pending) :
    load limit pending word = none := by
  cases hp : PrefixCode.parseNat word with
  | none => simp [load, hp]
  | some pair => obtain ⟨i, rest⟩ := pair; simp [load, hp, show ¬ pending + i < limit by omega]

theorem load_step (limit pending : Nat) (word : BitString) (h : pending < limit) :
    load limit pending word =
      match front word with
      | none => none
      | some false => some (pending, advance word)
      | some true => load limit (pending + 1) (advance word) := by
  cases hp : PrefixCode.parseNat word with
  | none => simp [load, front, hp]
  | some pair =>
    obtain ⟨i, rest⟩ := pair
    have he := PrefixCode.parseNat_reconstruct word i rest hp
    cases i with
    | zero =>
      have hw : word = false :: rest := by simpa [PrefixCode.encodeNat] using he.symm
      rw [hw]
      simp [load, front_zero, advance, padTail, PrefixCode.parseNat, h]
    | succ i =>
      have hw : word = true :: (PrefixCode.encodeNat i ++ rest) := by
        simpa [PrefixCode.encodeNat, List.replicate_succ] using he.symm
      have hf : front word = some true := by
        rw [hw]; exact front_one _ (by simp [PrefixCode.parseNat_encodeNat])
      have ha : advance word = PrefixCode.encodeNat i ++ (rest ++ [true]) := by
        rw [advance, hf, hw]; simp [padTail, List.append_assoc]
      rw [hf, ha]
      have ht : rest ++ List.replicate (i + 1 + 1) true = (rest ++ [true]) ++ List.replicate (i + 1) true := by
        simp [List.replicate_succ, List.append_assoc]
      simp [load, hp, PrefixCode.parseNat_encodeNat, ht, show pending + (i + 1) = pending + 1 + i by omega]

theorem loaded (limit pending : Nat) (word : BitString) (index : Nat) (rest : BitString)
    (h : load limit pending word = some (index, rest)) :
    index < limit ∧ rest.length = word.length := by
  cases hp : PrefixCode.parseNat word with
  | none => simp [load, hp] at h
  | some pair =>
    obtain ⟨i, tail⟩ := pair
    have he := congrArg List.length (PrefixCode.parseNat_reconstruct word i tail hp)
    simp only [List.length_append, PrefixCode.encodeNat_length] at he
    simp only [load, hp] at h
    change (if pending + i < limit then some (pending + i, tail ++ List.replicate (i + 1) true) else none) = _ at h
    split at h
    · cases h; exact ⟨by assumption, by simp only [List.length_append, List.length_replicate]; omega⟩
    · cases h

/-- A successful fresh load supplies the actual selected list element and
the unpadded parse suffix required by the physical decoder contract. -/
theorem selected (choices : List α) (word : BitString) (index : Nat) (rest : BitString)
    (h : load choices.length 0 word = some (index, rest)) :
    ∃ pre tr post tail, choices = pre ++ tr :: post ∧ pre.length = index ∧
      PrefixCode.parseNat word = some (pre.length, tail) ∧
      rest = tail ++ List.replicate (pre.length + 1) true := by
  have hi := (loaded choices.length 0 word index rest h).1
  cases hp : PrefixCode.parseNat word with
  | none => simp [load, hp] at h
  | some pair =>
    obtain ⟨i, tail⟩ := pair
    simp only [load, hp] at h
    change (if 0 + i < choices.length then some (0 + i, tail ++ List.replicate (i + 1) true) else none) = _ at h
    split at h
    · have he := Option.some.inj h
      have he' : i = index := by have := congrArg Prod.fst he; simpa using this
      subst i
      refine ⟨choices.take index, choices[index], choices.drop (index + 1), tail, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_cons_drop, List.take_append_drop]
      · simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      · simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      · simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] using (congrArg Prod.snd he).symm
    · cases h

/-- The zero terminator is the only point where the simulated transition
and replay clock advance. This theorem also justifies end/overflow rejection
specifically for a running simulated configuration. -/
theorem replay (M : EffNTM n) (c : Config n) (q : Fin n) (fuel pending : Nat) (word : BitString)
    (hq : c.state = .running q) :
    match load (M.choices q c.tape.read).length pending word with
    | none => (replayStream M c fuel pending word).accepts = false
    | some (index, rest) => (replayStream M c fuel pending word).final =
        match fuel with
        | 0 => none
        | fuel + 1 => (replayStream M (M.choiceStep c index) fuel 0 rest).final := by
  generalize hd : (M.choices q c.tape.read).length - pending = distance
  induction distance using Nat.strongRecOn generalizing pending word with
  | ind distance ih =>
    by_cases hi : pending < (M.choices q c.tape.read).length
    · rw [load_step _ _ _ hi]
      have he := replay_front M c fuel pending word
      cases hf : front word with
      | none =>
        simp only [hf] at he ⊢
        simp [ReplayResult.accepts, he, hq, MachineState.isAccept]
      | some b =>
        cases b
        · simpa only [hf] using he
        · have hh := ih ((M.choices q c.tape.read).length - (pending + 1)) (by omega)
            (pending + 1) (advance word) rfl
          simp only [hf] at he ⊢
          cases hl : load (M.choices q c.tape.read).length (pending + 1) (advance word) with
          | none =>
            simp only [hl] at hh ⊢
            simpa only [ReplayResult.accepts, he] using hh
          | some pair => simpa only [hl, he] using hh
    · rw [overflow _ _ _ (by omega)]
      exact running_overflow M c q fuel pending word hq (by omega)

end PNP.Complexity.CertificateIndex
