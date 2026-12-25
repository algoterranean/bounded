import PNP.TM.ConfigurationCoding
import PNP.FiniteStrings

/-! Compact, bijective numerical coding of binary words, and its conversion
to the exact symbol-list representation used by machine configurations. -/
namespace PNP.Strings

def wordCode : BitString → Nat
  | [] => 0
  | bit :: rest => 2 * wordCode rest + 1 + bit.toNat

def wordDecode (code : Nat) : BitString :=
  if h : code = 0 then [] else
    (code % 2 == 0) :: wordDecode ((code - 1) / 2)
termination_by code
decreasing_by omega

theorem wordDecode_zero : wordDecode 0 = [] := by rw [wordDecode]; rfl

theorem wordDecode_cons (bit : Bool) (tail : Nat) :
    wordDecode (2 * tail + 1 + bit.toNat) = bit :: wordDecode tail := by
  rw [wordDecode, dif_neg (by cases bit <;> simp <;> omega)]
  have ht : (2 * tail + 1 + bit.toNat - 1) / 2 = tail := by cases bit <;> simp <;> omega
  have hb : ((2 * tail + 1 + bit.toNat) % 2 == 0) = bit := by cases bit <;> simp <;> omega
  rw [ht, hb]

theorem wordDecode_code (input : BitString) : wordDecode (wordCode input) = input := by
  induction input with
  | nil => exact wordDecode_zero
  | cons bit rest ih => rw [wordCode, wordDecode_cons, ih]

theorem wordCode_decode (code : Nat) : wordCode (wordDecode code) = code := by
  induction code using Nat.strongRecOn with
  | ind code ih =>
      rw [wordDecode]
      split
      next hz => subst code; rfl
      next hn =>
        rw [wordCode, ih ((code-1)/2) (by omega)]
        by_cases he : code % 2 = 0
        · simp only [he, beq_self_eq_true, Bool.toNat_true]; omega
        · have hodd : code % 2 = 1 := by omega
          simp only [hodd, Nat.reduceBEq, Bool.toNat_false]; omega

theorem wordCode_inj {s t : BitString} (h : wordCode s = wordCode t) : s = t := by
  have := congrArg wordDecode h
  simpa only [wordDecode_code] using this

theorem wordCode_length_bounds (input : BitString) :
    2 ^ input.length ≤ wordCode input + 1 ∧ wordCode input + 1 < 2 ^ (input.length + 1) := by
  induction input with
  | nil => decide
  | cons bit rest ih =>
      simp only [List.length_cons, wordCode, Nat.pow_succ]
      cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem wordCode_lt_bound (input : BitString) (bound : Nat) :
    wordCode input + 1 < 2 ^ (bound + 1) ↔ input.length ≤ bound := by
  induction bound generalizing input with
  | zero =>
      cases input with
      | nil => decide
      | cons bit rest => cases bit <;> simp [wordCode]
  | succ bound ih =>
      cases input with
      | nil =>
          have hp : 0 < 2 ^ (bound+1) := Nat.pow_pos (by decide)
          simp only [wordCode, List.length_nil, Nat.zero_le, iff_true, Nat.pow_succ]
          rw [Nat.pow_succ] at hp
          omega
      | cons bit rest =>
          rw [List.length_cons, Nat.succ_le_succ_iff, ← ih, wordCode, Nat.pow_succ 2 (bound+1)]
          cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem wordDecode_length_bound (code bound : Nat) :
    (wordDecode code).length ≤ bound ↔ code + 1 < 2 ^ (bound+1) := by
  rw [← wordCode_lt_bound, wordCode_decode]

theorem mem_stringsThrough_code (input : BitString) (bound : Nat) :
    input ∈ stringsThrough bound ↔ wordCode input + 1 < 2 ^ (bound+1) := by
  rw [mem_stringsThrough, wordCode_lt_bound]

end PNP.Strings

namespace PNP.TM.Encoding
open PNP.Strings

def inputSymbolsCode (input : BitString) : Nat := symbolListCode (input.map bitToSymbol)

theorem inputSymbolsCode_nil : inputSymbolsCode [] = 0 := rfl

theorem inputSymbolsCode_cons (bit : Bool) (rest : BitString) :
    inputSymbolsCode (bit :: rest) = pairCode (bit.toNat + 1) (inputSymbolsCode rest) := by
  cases bit <;> rfl

/-- Each row pairs a compact word code with its canonical tape-symbol code. -/
def inputRow (input : BitString) : Nat := pairCode (wordCode input) (inputSymbolsCode input)

def InputCell (source target : Nat) : Prop :=
  ∃ bit : Bool, ∃ tail symbols,
    source = pairCode (2 * tail + 1 + bit.toNat) (pairCode (bit.toNat + 1) symbols) ∧
    target = pairCode tail symbols

theorem inputCell_cons (bit : Bool) (rest : BitString) :
    InputCell (inputRow (bit :: rest)) (inputRow rest) := by
  exact ⟨bit, wordCode rest, inputSymbolsCode rest, by rw [inputRow, wordCode, inputSymbolsCode_cons], rfl⟩

theorem inputCell_prepend (source : Nat) (rest : BitString) (h : InputCell source (inputRow rest)) :
    ∃ bit : Bool, source = inputRow (bit :: rest) := by
  obtain ⟨bit, tail, symbols, hs, ht⟩ := h
  have he := pairCode_inj ht
  refine ⟨bit, ?_⟩
  rw [inputRow, wordCode, inputSymbolsCode_cons, he.1, he.2]
  exact hs

theorem input_trace_word (v : Nat → Nat) (bound : Nat) (hz : v bound = 0)
    (hs : ∀ i, i < bound → InputCell (v i) (v (i+1))) :
    ∃ input, v 0 = inputRow input ∧ input.length = bound := by
  have h : ∀ remaining i, i + remaining = bound →
      ∃ input, v i = inputRow input ∧ input.length = remaining := by
    intro remaining
    induction remaining with
    | zero =>
        intro i hi
        refine ⟨[], ?_, rfl⟩
        have he : i = bound := by omega
        exact he ▸ hz
    | succ remaining ih =>
        intro i hi
        obtain ⟨rest, hr, hl⟩ := ih (i+1) (by omega)
        obtain ⟨bit, hb⟩ := inputCell_prepend (v i) rest (by rw [← hr]; exact hs i (by omega))
        exact ⟨bit :: rest, hb, by simp [hl]⟩
  exact h bound 0 (Nat.zero_add bound)

theorem inputRow_drop_step (input : BitString) (i : Nat) (hi : i < input.length) :
    InputCell (inputRow (input.drop i)) (inputRow (input.drop (i+1))) := by
  induction input generalizing i with
  | nil => simp at hi
  | cons bit rest ih =>
      cases i with
      | zero => exact inputCell_cons bit rest
      | succ i => exact ih i (by simpa using hi)

end PNP.TM.Encoding
