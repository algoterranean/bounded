import PNP.Complexity.CertificateStream

/-! Once replay is in a halted state, indices no longer matter. Acceptance
still requires enough clock for every remaining zero terminator. -/
namespace PNP.Complexity.HaltedCertificate
open PNP.Strings PNP.TM UniversalBoundedNP

def zeros : BitString → Nat
  | [] => 0
  | false :: rest => zeros rest + 1
  | true :: rest => zeros rest

theorem decode_length (word : BitString) (pending : Nat) : (decodeAux word pending).length = zeros word := by
  induction word generalizing pending with
  | nil => rfl
  | cons b word ih => cases b <;> simp only [decodeAux, zeros, List.length_cons, ih]

theorem zeros_ones (count : Nat) : zeros (List.replicate count true) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

theorem zeros_append_ones (word : BitString) (count : Nat) : zeros (word ++ List.replicate count true) = zeros word := by
  induction word with
  | nil => exact zeros_ones count
  | cons b word ih => cases b <;> simp only [List.cons_append, zeros, ih]

theorem front_none (word : BitString) (h : CertificateStream.front word = none) :
    word = List.replicate word.length true ∧ zeros word = 0 := by
  have he := (PrefixCode.parseNat_none_iff word).mp ((CertificateStream.front_none_iff word).mp h)
  exact ⟨he, by rw [he]; exact zeros_ones _⟩

theorem advance (word : BitString) (b : Bool) (h : CertificateStream.front word = some b) :
    zeros (CertificateStream.advance word) + (if b then 0 else 1) = zeros word := by
  cases word with
  | nil => simp [CertificateStream.front, PrefixCode.parseNat] at h
  | cons a word =>
    have hb : a = b := by
      cases a with
      | false => simpa only [CertificateStream.front_zero, Option.some.injEq] using h
      | true =>
        cases hp : PrefixCode.parseNat word with
        | none => simp [CertificateStream.front, PrefixCode.parseNat, hp] at h
        | some pair =>
          have hf := CertificateStream.front_one word (by simp [hp])
          simpa only [hf, Option.some.injEq] using h
    subst b
    simp only [CertificateStream.advance, h, Option.isSome_some, ↓reduceIte, CertificateStream.padTail]
    have hz : zeros (word ++ [true]) = zeros word := zeros_append_ones word 1
    cases a <;> simp only [zeros, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

theorem accepting (M : EffNTM n) (c : Config n) (fuel pending : Nat) (word : BitString)
    (hc : c.state = .halted .accept) :
    (replayStream M c fuel pending word).accepts = decide (zeros word ≤ fuel) := by
  unfold ReplayResult.accepts
  rw [replayStream_final, decode_length, M.runChoices_halted c _ hc]
  by_cases h : zeros word ≤ fuel <;> simp [h, hc, MachineState.isAccept]

theorem rejecting (M : EffNTM n) (c : Config n) (fuel pending : Nat) (word : BitString)
    (hc : c.state = .halted .reject) : (replayStream M c fuel pending word).accepts = false :=
  CertificateStream.rejecting M c fuel pending word hc

end PNP.Complexity.HaltedCertificate
