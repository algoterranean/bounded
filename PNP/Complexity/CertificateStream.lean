import PNP.Complexity.StreamingCertificates

/-! A fixed-length binary queue for streaming certificates. Consumed cells
are filled with ones at the right. The decoder ignores that padding. A
front operation reports end as soon as no zero terminator remains, avoiding
an endless loop through padding without storing an additional cursor. -/

namespace PNP.Complexity.CertificateStream

open PNP.Strings PNP.TM UniversalBoundedNP

def padTail : BitString → BitString
  | [] => []
  | _ :: rest => rest ++ [true]

def front (word : BitString) : Option Bool :=
  (PrefixCode.parseNat word).map (fun p => p.1 != 0)

def advance (word : BitString) : BitString :=
  if (front word).isSome then padTail word else word

/-- Number of cells through the final zero, excluding ignored trailing ones. -/
def work : BitString → Nat
  | [] => 0
  | false :: rest => work rest + 1
  | true :: rest => if work rest = 0 then 0 else work rest + 1

theorem decode_ones (count pending : Nat) : decodeAux (List.replicate count true) pending = [] := by
  induction count generalizing pending with
  | zero => rfl
  | succ count ih => exact ih (pending + 1)

theorem decode_append_ones (word : BitString) (count pending : Nat) :
    decodeAux (word ++ List.replicate count true) pending = decodeAux word pending := by
  induction word generalizing pending with
  | nil => exact decode_ones count pending
  | cons b word ih => cases b <;> simp only [List.cons_append, decodeAux, ih]

theorem replay_append_ones (M : EffNTM n) (c : Config n) (fuel pending : Nat)
    (word : BitString) (count : Nat) :
    (replayStream M c fuel pending (word ++ List.replicate count true)).final =
      (replayStream M c fuel pending word).final := by
  simp only [replayStream_final, decode_append_ones]

theorem front_none (word : BitString) (hp : PrefixCode.parseNat word = none) : front word = none := by
  simp [front, hp]

theorem front_zero (rest : BitString) : front (false :: rest) = some false := rfl

theorem front_one (rest : BitString) (hp : (PrefixCode.parseNat rest).isSome = true) :
    front (true :: rest) = some true := by
  cases he : PrefixCode.parseNat rest with
  | none => simp [he] at hp
  | some pair => obtain ⟨v, tail⟩ := pair; simp [front, PrefixCode.parseNat, he]

theorem front_none_iff (word : BitString) : front word = none ↔ PrefixCode.parseNat word = none := by
  simp [front]

theorem advance_length (word : BitString) : (advance word).length = word.length := by
  cases word <;> simp [advance, padTail]; split <;> simp

theorem work_le_length (word : BitString) : work word ≤ word.length := by
  induction word with
  | nil => exact Nat.le_refl _
  | cons b word ih =>
    cases b
    · exact Nat.add_le_add_right ih 1
    · simp only [work, List.length_cons]; split <;> omega

theorem work_ones (count : Nat) : work (List.replicate count true) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, work, ih]

theorem work_append_ones (word : BitString) (count : Nat) :
    work (word ++ List.replicate count true) = work word := by
  induction word with
  | nil => exact work_ones count
  | cons b word ih => cases b <;> simp [work, ih]

theorem work_zero_iff (word : BitString) : work word = 0 ↔ PrefixCode.parseNat word = none := by
  induction word with
  | nil => simp [work, PrefixCode.parseNat]
  | cons b word ih =>
    cases b
    · simp [work, PrefixCode.parseNat]
    · cases hp : PrefixCode.parseNat word <;> simp_all [work, PrefixCode.parseNat]

theorem front_progress (word : BitString) (b : Bool) (hp : front word = some b) :
    work (advance word) + 1 = work word := by
  cases word with
  | nil => simp [front, PrefixCode.parseNat] at hp
  | cons bit rest =>
    have he : work (rest ++ [true]) = work rest := work_append_ones rest 1
    simp only [advance, hp, Option.isSome_some, ↓reduceIte, padTail, he]
    cases bit
    · rfl
    · have hn : work rest ≠ 0 := by
        intro hz
        have hnone := (work_zero_iff rest).mp hz
        simp [front, PrefixCode.parseNat, hnone] at hp
      simp only [work, hn, ↓reduceIte]

/-- One physical queue operation refines the original streaming result.
Padding changes inspection counts, so the claim is about the final result. -/
theorem replay_front (M : EffNTM n) (c : Config n) (fuel pending : Nat) (word : BitString) :
    (replayStream M c fuel pending word).final =
      match front word with
      | none => some c
      | some true => (replayStream M c fuel (pending + 1) (advance word)).final
      | some false => match fuel with
        | 0 => none
        | fuel + 1 => (replayStream M (M.choiceStep c pending) fuel 0 (advance word)).final := by
  cases hp : PrefixCode.parseNat word with
  | none =>
    have he := (PrefixCode.parseNat_none_iff word).mp hp
    rw [front_none word hp]
    simp only [replayStream_final]
    rw [he, decode_ones]
    simp [EffNTM.runChoices]
  | some pair =>
    obtain ⟨i, rest⟩ := pair
    have he := PrefixCode.parseNat_reconstruct word i rest hp
    cases i with
    | zero =>
      have hw : word = false :: rest := by simpa [PrefixCode.encodeNat] using he.symm
      rw [hw]
      simp only [front_zero, advance, Option.isSome_some, ↓reduceIte, padTail]
      cases fuel with
      | zero => rfl
      | succ fuel => exact (replay_append_ones M (M.choiceStep c pending) fuel 0 rest 1).symm
    | succ i =>
      have hw : word = true :: (PrefixCode.encodeNat i ++ rest) := by
        simpa [PrefixCode.encodeNat, List.replicate_succ] using he.symm
      rw [hw]
      have hr : PrefixCode.parseNat (PrefixCode.encodeNat i ++ rest) = some (i, rest) := PrefixCode.parseNat_encodeNat i rest
      have hf := front_one (PrefixCode.encodeNat i ++ rest) (by simp [hr])
      simp only [hf, advance, Option.isSome_some, ↓reduceIte, padTail, replayStream]
      exact (replay_append_ones M c fuel (pending + 1) (PrefixCode.encodeNat i ++ rest) 1).symm

theorem rejecting (M : EffNTM n) (c : Config n) (fuel pending : Nat) (word : BitString)
    (hc : c.state = .halted .reject) : (replayStream M c fuel pending word).accepts = false := by
  unfold ReplayResult.accepts
  rw [replayStream_final, M.runChoices_halted c _ hc]
  by_cases h : (decodeAux word pending).length ≤ fuel
  all_goals simp [h, hc, MachineState.isAccept]

/-- Early overflow rejection is sound in the running-state loader, even
for an unfinished final block. It is not a rule for accepting halt states. -/
theorem running_overflow (M : EffNTM n) (c : Config n) (q : Fin n) (fuel pending : Nat) (word : BitString)
    (hq : c.state = .running q) (hi : (M.choices q c.tape.read).length ≤ pending) :
    (replayStream M c fuel pending word).accepts = false := by
  induction word generalizing fuel pending with
  | nil => simp [replayStream, ReplayResult.accepts, hq, MachineState.isAccept]
  | cons b word ih =>
    cases b
    · cases fuel with
      | zero => rfl
      | succ fuel =>
        have hr := M.choiceStep_running_none c pending hq (List.getElem?_eq_none hi)
        have hh := rejecting M (M.choiceStep c pending) fuel 0 word (by rw [hr])
        exact hh
    · exact ih fuel (pending + 1) (by omega)

end PNP.Complexity.CertificateStream
