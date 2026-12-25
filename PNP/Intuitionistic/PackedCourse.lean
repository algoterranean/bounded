import PNP.Intuitionistic.VerifierState

/-! Finite packed courses and their checked Buss-term size bound. -/
namespace PNP.Intuitionistic.SATArithmetic

def packCourse (B : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + B * packCourse B (fun i => f (i + 1)) n

theorem packCourse_lt (B : Nat) (f : Nat → Nat) (n : Nat)
    (hf : ∀ i, i < n → f i < B) : packCourse B f n < B ^ n := by
  induction n generalizing f with
  | zero => simp [packCourse]
  | succ n ih =>
      have hh := ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
      rw [packCourse, Nat.pow_succ, Nat.mul_comm (B ^ n) B]
      calc
        f 0 + B * packCourse B (fun i => f (i + 1)) n <
            B + B * packCourse B (fun i => f (i + 1)) n := Nat.add_lt_add_right (hf 0 (by omega)) _
        _ = B * (packCourse B (fun i => f (i + 1)) n + 1) := by
          simp [Nat.mul_add, Nat.add_comm]
        _ ≤ B * B ^ n := Nat.mul_le_mul_left B (by omega)

theorem packCourse_digit (B : Nat) (hB : 0 < B) (f : Nat → Nat) (n i : Nat)
    (hf : ∀ j, j < n → f j < B) (hi : i < n) :
    packCourse B f n / B ^ i % B = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero =>
          simp only [packCourse, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hf 0 (by omega))]
      | succ i =>
          have he : packCourse B f (n + 1) / B = packCourse B (fun j => f (j + 1)) n := by
            rw [packCourse, Nat.add_mul_div_left _ _ hB,
              Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add]
          have hpow : B ^ (i + 1) = B * B ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, ← Nat.div_div_eq_div_mul, he]
          exact ih _ i (fun j hj => hf (j + 1) (by omega)) (by omega)

theorem packCourse_top (B : Nat) (f : Nat → Nat) (n : Nat)
    (hf : 1 ≤ f n) : B ^ n ≤ packCourse B f (n + 1) := by
  induction n generalizing f with
  | zero => simp only [Nat.pow_zero, packCourse]; omega
  | succ n ih =>
      have hh := ih (fun i => f (i + 1)) hf
      rw [packCourse, Nat.pow_succ, Nat.mul_comm (B ^ n) B]
      exact Nat.le_trans (Nat.mul_le_mul_left B hh) (Nat.le_add_left _ _)

theorem packCourse_last (B : Nat) (f : Nat → Nat) (n : Nat) :
    packCourse B f (n + 1) = packCourse B f n + B ^ n * f n := by
  induction n generalizing f with
  | zero => simp [packCourse]
  | succ n ih =>
      rw [packCourse, ih, packCourse, Nat.mul_add, Nat.pow_succ]
      simp only [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm B]

theorem course_exponent_bound (L : Nat) (hL : 5 ≤ L) :
    8 * L * (L + 1) ≤ (L * L + 1) * (L * L + 1) := by
  have hs : 25 ≤ L * L := Nat.mul_le_mul hL hL
  have hc := Nat.mul_le_mul_right L hs
  have h8 : 8 * (L + 1) ≤ (L * L) * L := by omega
  calc
    8 * L * (L + 1) = L * (8 * (L + 1)) := by simp [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ L * ((L * L) * L) := Nat.mul_le_mul_left L h8
    _ = (L * L) * (L * L) := by simp [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

theorem certificateBound_eval (x a : ATerm) (ρ : NEnv) :
    (certificateBound x a).eval ρ =
      2 ^ ((bitLength (x.eval ρ + a.eval ρ + 16) * bitLength (x.eval ρ + a.eval ρ + 16) + 1) *
        (bitLength (x.eval ρ + a.eval ρ + 16) * bitLength (x.eval ρ + a.eval ρ + 16) + 1)) := by
  simp only [certificateBound, ATerm.eval, bitLength_two_pow]

theorem verifier_course_bits (x a n : Nat) (hn : n + 1 ≤ bitLength x) :
    verifierWidth n * (n + 1) ≤
      (bitLength (x + a + 16) * bitLength (x + a + 16) + 1) ^ 2 := by
  let L := bitLength (x + a + 16)
  have hL : 5 ≤ L := bitLength_mono (show 16 ≤ x + a + 16 by omega)
  have hnx : n ≤ x := by have := bitLength_le_self x; omega
  have hnL : n + 1 ≤ L := Nat.le_trans hn (bitLength_mono (by omega))
  have hw : bitLength (n + 8) ≤ L := bitLength_mono (by omega)
  have hd : verifierWidth n ≤ 8 * (L + 1) := Nat.mul_le_mul_left 8 (by omega)
  calc
    verifierWidth n * (n + 1) ≤ (8 * (L + 1)) * L := Nat.mul_le_mul hd hnL
    _ = 8 * L * (L + 1) := by simp [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (L * L + 1) * (L * L + 1) := course_exponent_bound L hL
    _ = _ := by simp [L, Nat.pow_succ]

theorem packCourse_certificateBound (x a n : Nat) (hn : n + 1 ≤ bitLength x)
    (f : Nat → Nat) (hf : ∀ i, i ≤ n → f i < 2 ^ verifierWidth n) (ρ : NEnv) :
    packCourse (2 ^ verifierWidth n) f (n + 1) ≤
      (certificateBound (.num x) (.num a)).eval ρ := by
  have hp := packCourse_lt (2 ^ verifierWidth n) f (n + 1) (fun i hi => hf i (by omega))
  have he := verifier_course_bits x a n hn
  rw [← Nat.pow_mul] at hp
  rw [certificateBound_eval]
  simp only [ATerm.eval]
  exact Nat.le_trans (Nat.le_of_lt hp)
    (Nat.pow_le_pow_right (by decide) (by simpa [Nat.pow_two] using he))

/-- The final nonzero row ensures that every field's divisor is within the
arithmetic graph's explicit coverage bound, even if earlier rows are zero. -/
theorem packCourse_field (d n : Nat) (hn : 1 ≤ n) (f : Nat → Nat)
    (hf : ∀ i, i ≤ n → f i < 2 ^ d) (hlast : 1 ≤ f n) (i : Nat) (hi : i ≤ n) (ρ : NEnv) :
    (field (.num (packCourse (2 ^ d) f (n + 1))) (.num i) (.num d) (.num (f i))).truth ρ := by
  rw [field_truth]
  simp only [ATerm.eval]
  have htop := packCourse_top (2 ^ d) f n hlast
  have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
  have hbase : 1 ≤ 2 ^ d := by omega
  have hiBound : 2 ^ (i * d) ≤ packCourse (2 ^ d) f (n + 1) := by
    calc
      2 ^ (i * d) = (2 ^ d) ^ i := by rw [Nat.mul_comm i d, Nat.pow_mul]
      _ ≤ (2 ^ d) ^ n := Nat.pow_le_pow_right hbase hi
      _ ≤ _ := htop
  have hdBound : 2 ^ d ≤ packCourse (2 ^ d) f (n + 1) := by
    calc
      2 ^ d = (2 ^ d) ^ 1 := by simp
      _ ≤ (2 ^ d) ^ n := Nat.pow_le_pow_right hbase hn
      _ ≤ _ := htop
  refine ⟨by omega, by omega, ?_⟩
  have hdigit := packCourse_digit (2 ^ d) hpow f (n + 1) i
    (fun j hj => hf j (by omega)) (by omega)
  simpa only [← Nat.pow_mul, Nat.mul_comm d i] using hdigit.symm

end PNP.Intuitionistic.SATArithmetic
