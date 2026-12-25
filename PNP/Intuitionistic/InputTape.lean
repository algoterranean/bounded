import PNP.Intuitionistic.MachineConfiguration

/-! The input stack is a base-four tape, in input-reading order. A binary
zero is stored as symbol 1 and a binary one as symbol 2, preserving leading
zero bits and distinguishing both from the implicit blank symbol 0. -/
namespace PNP.Intuitionistic.SATArithmetic

def inputTape (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x / 2 ^ n % 2 + 1 + 4 * inputTape x n

theorem inputTape_lt (x n : Nat) : inputTape x n < 4 ^ n := by
  induction n with
  | zero => simp [inputTape]
  | succ n ih =>
      have := Nat.mod_lt (x / 2 ^ n) (by decide : 0 < 2)
      rw [inputTape, Nat.pow_succ]
      omega

theorem inputTape_lower (x n : Nat) : 4 ^ n ≤ inputTape x (n + 1) := by
  induction n with
  | zero => simp [inputTape]
  | succ n ih =>
      rw [inputTape, Nat.pow_succ]
      omega

theorem inputTape_head (x n : Nat) : inputTape x (n + 1) % 4 = x / 2 ^ n % 2 + 1 := by
  have := Nat.mod_lt (x / 2 ^ n) (by decide : 0 < 2)
  simp [inputTape, Nat.add_mod, Nat.mod_eq_of_lt (show x / 2 ^ n % 2 + 1 < 4 by omega)]

theorem inputTape_tail (x n : Nat) : inputTape x (n + 1) / 4 = inputTape x n := by
  have := Nat.mod_lt (x / 2 ^ n) (by decide : 0 < 2)
  rw [inputTape, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
    Nat.div_eq_of_lt (show x / 2 ^ n % 2 + 1 < 4 by omega), Nat.zero_add]

theorem radix4_shift (z i : Nat) : z / 4 ^ (i + 1) = (z / 4) / 4 ^ i := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (4 ^ i) 4]

theorem inputTape_digit (x n i : Nat) (hi : i < n) :
    inputTape x n / 4 ^ i % 4 = x / 2 ^ (n - i - 1) % 2 + 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simpa using inputTape_head x n
      | succ i =>
          rw [radix4_shift, inputTape_tail, ih i (by omega)]
          congr 4 <;> omega

theorem radix4_ext (n u v : Nat) (hu : u < 4 ^ n) (hv : v < 4 ^ n)
    (digits : ∀ i, i < n → u / 4 ^ i % 4 = v / 4 ^ i % 4) : u = v := by
  induction n generalizing u v with
  | zero => simp only [Nat.pow_zero] at hu hv; omega
  | succ n ih =>
      have hlow : u % 4 = v % 4 := by simpa using digits 0 (by omega)
      have hu' : u / 4 < 4 ^ n := by
        have := Nat.div_add_mod u 4
        rw [Nat.pow_succ] at hu
        omega
      have hv' : v / 4 < 4 ^ n := by
        have := Nat.div_add_mod v 4
        rw [Nat.pow_succ] at hv
        omega
      have he := ih (u / 4) (v / 4) hu' hv' (fun i hi => by
        rw [← radix4_shift, ← radix4_shift]
        exact digits (i + 1) (by omega))
      have := Nat.div_add_mod u 4
      have := Nat.div_add_mod v 4
      omega

/-- The digit-wise specification determines the complete tape code. -/
theorem inputTape_iff_digits (x n R : Nat) :
    (R < 4 ^ n ∧ ∀ i, i < n → R / 4 ^ i % 4 = x / 2 ^ (n - i - 1) % 2 + 1) ↔
      R = inputTape x n := by
  constructor
  · rintro ⟨hR, hd⟩
    exact radix4_ext n R (inputTape x n) hR (inputTape_lt x n)
      (fun i hi => (hd i hi).trans (inputTape_digit x n i hi).symm)
  · rintro rfl
    exact ⟨inputTape_lt x n, inputTape_digit x n⟩

theorem two_pow_twice (i : Nat) : 2 ^ (2 * i) = 4 ^ i := by rw [Nat.pow_mul]

theorem inputDigit_certificate (x R n i : Nat) :
    (∃ j, j ≤ x + R + 2 ∧ ∃ b, b ≤ x + R + 2 ∧
      ∃ p, p ≤ x + R + 2 ∧ ∃ q, q ≤ x + R + 2 ∧ ∃ r, r ≤ x + R + 2 ∧
      j + i + 1 = n ∧ b = x / 2 ^ j % 2 ∧ p = 2 ^ (2 * i) ∧
      R = (4 * q + (b + 1)) * p + r ∧ r + 1 ≤ p) ↔
    i < n ∧ n - i - 1 ≤ x + R + 2 ∧
      R / 4 ^ i % 4 = x / 2 ^ (n - i - 1) % 2 + 1 := by
  constructor
  · rintro ⟨j, hj, b, _, p, _, q, _, r, _, hn, hb, hp, hR, hr⟩
    have he : j = n - i - 1 := by omega
    subst j
    rw [two_pow_twice] at hp
    subst p
    have hd := quotient_of_decomposition (Nat.pow_pos (by decide)) hR (by omega)
    have hm := Nat.mod_lt (x / 2 ^ (n - i - 1)) (by decide : 0 < 2)
    refine ⟨by omega, hj, ?_⟩
    rw [hd]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show b + 1 < 4 by omega), hb]
  · rintro ⟨hi, hj, hd⟩
    have hp : 4 ^ i ≤ R := by
      by_cases h : 4 ^ i ≤ R
      · exact h
      · have hz : R < 4 ^ i := by omega
        simp only [Nat.div_eq_of_lt hz, Nat.zero_mod] at hd
        omega
    have hb := Nat.mod_lt (x / 2 ^ (n - i - 1)) (by decide : 0 < 2)
    have hq := Nat.div_le_self R (4 ^ i)
    have hq' := Nat.div_le_self (R / 4 ^ i) 4
    have hr := Nat.mod_le R (4 ^ i)
    refine ⟨n - i - 1, hj, x / 2 ^ (n - i - 1) % 2, by omega,
      4 ^ i, by omega, R / 4 ^ i / 4, by omega, R % 4 ^ i, by omega,
      by omega, rfl, (two_pow_twice i).symm, ?_, ?_⟩
    · have he := Nat.div_add_mod (R / 4 ^ i) 4
      rw [hd] at he
      have hR := (Nat.div_add_mod R (4 ^ i)).symm
      rw [← he] at hR
      simpa only [Nat.mul_comm] using hR
    · have := Nat.mod_lt R (Nat.pow_pos (by decide : 0 < 4) : 0 < 4 ^ i)
      omega

theorem inputDigit_truth (x R n p i : ATerm) (ρ : NEnv) :
    (inputDigit x R n p i).truth ρ ↔
      i.eval ρ < n.eval ρ ∧ n.eval ρ - i.eval ρ - 1 ≤ x.eval ρ + R.eval ρ + 2 ∧
      R.eval ρ / 4 ^ i.eval ρ % 4 = x.eval ρ / 2 ^ (n.eval ρ - i.eval ρ - 1) % 2 + 1 := by
  let ts := (x + R + 2) :: [x, R, n, p, i]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v a : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v a) = t.eval σ := eval_set_ge_fresh h σ v a hv
  have hx := ht x (by simp [ts])
  have hR := ht R (by simp [ts])
  have hn := ht n (by simp [ts])
  have hi := ht i (by simp [ts])
  dsimp only [ts] at hx hR hn hi
  simp only [inputDigit, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    bit_truth, pow2_truth, Formula.lt, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hx, hR, hn, hi, NEnv.set, if_neg]
  simp only [ite_true]
  exact inputDigit_certificate _ _ _ _

theorem inputStack_certificate (x R : Nat) :
    (∃ n, n ≤ 4 * (x + R + 2) ∧ ∃ p, p ≤ 4 * (x + R + 2) ∧
      1 ≤ x ∧ n + 1 = bitLength x ∧ p = 4 ^ n ∧ R + 1 ≤ p ∧
      ∀ i, i < n → i < n ∧ n - i - 1 ≤ x + R + 2 ∧
        R / 4 ^ i % 4 = x / 2 ^ (n - i - 1) % 2 + 1) ↔
    1 ≤ x ∧ R = inputTape x (bitLength x - 1) := by
  constructor
  · rintro ⟨n, _, p, _, hx, hn, rfl, hR, hd⟩
    have he : n = bitLength x - 1 := by omega
    subst n
    exact ⟨hx, (inputTape_iff_digits _ _ _).mp ⟨by omega, fun i hi => (hd i hi).2.2⟩⟩
  · rintro ⟨hx, rfl⟩
    let n := bitLength x - 1
    have hx0 : x ≠ 0 := by omega
    have hn : n + 1 = bitLength x := by simp [n, bitLength, hx0]
    have hlen := bitLength_le_self x
    have hp : 4 ^ n ≤ 4 * (x + inputTape x n + 2) := by
      cases n with
      | zero => simp only [Nat.pow_zero, inputTape]; omega
      | succ n =>
          have := inputTape_lower x n
          rw [Nat.pow_succ]
          omega
    refine ⟨n, by omega, 4 ^ n, hp, hx, hn, rfl, ?_, ?_⟩
    · change inputTape x n + 1 ≤ 4 ^ n
      have := inputTape_lt x n; omega
    · intro i hi
      exact ⟨hi, by omega, inputTape_digit x n i hi⟩

/-- Full meaning of the frozen input-stack formula, in both directions. -/
theorem inputStack_truth (x R : ATerm) (ρ : NEnv) :
    (inputStack x R).truth ρ ↔
      1 ≤ x.eval ρ ∧ R.eval ρ = inputTape (x.eval ρ) (bitLength (x.eval ρ) - 1) := by
  let ts := (4 * (x + R + 2)) :: [x, R]
  let s := fresh ts
  let j := fresh (.var s :: [x, R, .var s, .var (s + 1)])
  have hj : s + 1 < j := var_lt_fresh
    (by simp : ATerm.var (s + 1) ∈ .var s :: [x, R, .var s, .var (s + 1)]) (by simp [ATerm.vars])
  have hx (σ : NEnv) (v a : Nat) (hv : s ≤ v) : x.eval (σ.set v a) = x.eval σ :=
    eval_set_ge_fresh (by simp [ts] : x ∈ ts) σ v a hv
  have hR (σ : NEnv) (v a : Nat) (hv : s ≤ v) : R.eval (σ.set v a) = R.eval σ :=
    eval_set_ge_fresh (by simp [ts] : R ∈ ts) σ v a hv
  dsimp only [s, ts, j] at hx hR hj
  simp only [inputStack, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    forallLt_truth, inputDigit_truth, pow2_truth, Formula.lt, ATerm.eval, NEnv.set_same,
    two_pow_twice]
  simp (disch := omega) only [hx, hR, NEnv.set, if_neg]
  simp only [ite_true]
  exact inputStack_certificate _ _

end PNP.Intuitionistic.SATArithmetic
