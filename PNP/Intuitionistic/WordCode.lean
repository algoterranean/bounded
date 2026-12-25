import PNP.Intuitionistic.VerifierWord
import PNP.Intuitionistic.TMCompilation

/-! Encode a binary word as the positive number `1w`. Leading payload zeroes
are preserved. This also encodes arbitrary finite Boolean assignments. -/
namespace PNP.Intuitionistic.SATArithmetic.WordCode

open PNP.Strings

def value : BitString → Nat
  | [] => 0
  | b :: rest => b.toNat * 2 ^ rest.length + value rest

def code (word : BitString) : Nat := 2 ^ word.length + value word

theorem value_bound (word : BitString) : value word < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons b rest ih => cases b <;> simp only [value, Bool.toNat_false, Bool.toNat_true,
      Nat.zero_mul, Nat.one_mul, Nat.zero_add, List.length_cons, Nat.pow_succ] <;> omega

theorem positive (word : BitString) : 1 ≤ code word := by
  have := Nat.two_pow_pos word.length
  simp only [code]
  omega

theorem length (word : BitString) : bitLength (code word) = word.length + 1 := by
  have hp := Nat.two_pow_pos word.length
  have hv := value_bound word
  have hi : code word < 2 ^ (word.length + 1) := by rw [code, Nat.pow_succ]; omega
  have hu := bitLength_le_of_lt_pow hi
  have hl : word.length ≤ (code word).log2 :=
    (Nat.le_log2 (by have := positive word; omega)).mpr (by simp [code])
  simp only [bitLength, show code word ≠ 0 by have := positive word; omega, ↓reduceIte] at hu ⊢
  omega

theorem inputWord_add_pow (n x k : Nat) :
    BlockInput.inputWord (x + 2 ^ n * k) n = BlockInput.inputWord x n := by
  induction n generalizing x k with
  | zero => rfl
  | succ n ih =>
      simp only [BlockInput.inputWord, Nat.pow_succ]
      have hd : (x + 2 ^ n * 2 * k) / 2 ^ n = x / 2 ^ n + 2 * k := by
        rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)]
      rw [hd]
      have hm : (x / 2 ^ n + 2 * k) % 2 = x / 2 ^ n % 2 := by omega
      rw [hm]
      congr 1
      simpa only [Nat.mul_assoc] using ih x (2 * k)

theorem inputWord_value (word : BitString) : BlockInput.inputWord (value word) word.length = word := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.length_cons, BlockInput.inputWord, value]
      have hv := value_bound rest
      have hd : (b.toNat * 2 ^ rest.length + value rest) / 2 ^ rest.length = b.toNat := by
        rw [Nat.mul_comm b.toNat, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hv, Nat.add_zero]
      rw [hd]
      have ht : BlockInput.inputWord (b.toNat * 2 ^ rest.length + value rest) rest.length = rest := by
        rw [Nat.add_comm, Nat.mul_comm, inputWord_add_pow, ih]
      rw [ht]
      cases b <;> rfl

theorem inputWord_code (word : BitString) : BlockInput.inputWord (code word) word.length = word := by
  unfold code
  rw [Nat.add_comm]
  simpa only [Nat.mul_one] using (inputWord_add_pow word.length (value word) 1).trans (inputWord_value word)

theorem word_code (word : BitString) : TMCompilation.word (code word) = word := by
  simp only [TMCompilation.word, length, Nat.add_sub_cancel, inputWord_code]

theorem digit (word : BitString) (j : Nat) (hj : j < word.length) :
    (code word / 2 ^ (word.length - j - 1) % 2 == 1) = word[j] := by
  have h := VerifierWord.word_get (code word) word.length j hj
  simpa only [inputWord_code] using h.symm

theorem value_inputWord (x n : Nat) : value (BlockInput.inputWord x n) = x % 2 ^ n := by
  induction n with
  | zero => simp [BlockInput.inputWord, value, Nat.mod_one]
  | succ n ih =>
      have hb : x / 2 ^ n % 2 = 0 ∨ x / 2 ^ n % 2 = 1 := by omega
      simp only [BlockInput.inputWord, value, BlockInput.inputWord_length, ih, Nat.pow_succ, Nat.mod_mul]
      rcases hb with hb | hb <;> simp [hb, Nat.add_comm, Nat.mul_comm]

/-- Every positive arithmetic word code is in the image, not only codes
constructed from a source list. This is needed for all-input complexity. -/
theorem code_word {x : Nat} (hx : 1 ≤ x) : code (TMCompilation.word x) = x := by
  have hx0 : x ≠ 0 := by omega
  have hl : bitLength x - 1 + 1 = bitLength x := by simp [bitLength, hx0]
  have hlo : 2 ^ (bitLength x - 1) ≤ x := by
    simpa [bitLength, hx0] using Nat.log2_self_le hx0
  have hhi := lt_two_pow_bitLength x
  rw [← hl, Nat.pow_succ] at hhi
  have hdiv : x / 2 ^ (bitLength x - 1) = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)
  simp only [code, TMCompilation.word, BlockInput.inputWord_length, value_inputWord]
  have he := Nat.div_add_mod x (2 ^ (bitLength x - 1))
  simpa only [hdiv, Nat.mul_one] using he

end PNP.Intuitionistic.SATArithmetic.WordCode
