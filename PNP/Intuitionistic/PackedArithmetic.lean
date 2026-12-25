import PNP.Intuitionistic.ArithmeticSemantics

/-! Meanings of the bit and packed-field arithmetic graphs. A field is
defined only when both powers used in its certificate fit its stated bound;
the coverage conditions are explicit rather than silently dropped. -/
namespace PNP.Intuitionistic.SATArithmetic

theorem quotient_of_decomposition {z q p r : Nat} (hp : 0 < p)
    (hz : z = q * p + r) (hr : r < p) : z / p = q := by
  rw [hz, Nat.add_comm, Nat.add_mul_div_right r q hp, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem bit_certificate_iff (z i b : Nat) :
    (b ≤ 1 ∧ ((bitLength z ≤ i ∧ b = 0) ∨
      ∃ p, p ≤ 2 * z + 2 ∧ ∃ q, q ≤ 2 * z + 2 ∧
      ∃ r, r ≤ 2 * z + 2 ∧ ∃ s, s ≤ 2 * z + 2 ∧
      p = 2 ^ i ∧ z = q * p + r ∧ r + 1 ≤ p ∧ q = 2 * s + b)) ↔
      b = z / 2 ^ i % 2 := by
  constructor
  · rintro ⟨hb, hhigh | hlow⟩
    · have hz : z < 2 ^ i := Nat.lt_of_lt_of_le (lt_two_pow_bitLength z)
        (Nat.pow_le_pow_right (by decide) hhigh.1)
      simp [Nat.div_eq_of_lt hz, hhigh.2]
    · obtain ⟨p, _, q, _, r, _, s, _, hp, hz, hr, hq⟩ := hlow
      subst p
      rw [quotient_of_decomposition (Nat.pow_pos (by decide)) hz (by omega), hq]
      simp [Nat.add_mod, Nat.mod_eq_of_lt (show b < 2 by omega)]
  · intro hb
    have hsmall : b ≤ 1 := by have := Nat.mod_lt (z / 2 ^ i) (by decide : 0 < 2); omega
    refine ⟨hsmall, ?_⟩
    by_cases hi : bitLength z ≤ i
    · have hz : z < 2 ^ i := Nat.lt_of_lt_of_le (lt_two_pow_bitLength z)
        (Nat.pow_le_pow_right (by decide) hi)
      exact Or.inl ⟨hi, by simpa [Nat.div_eq_of_lt hz] using hb⟩
    · apply Or.inr
      have hz0 : z ≠ 0 := by intro h; subst z; simp [bitLength] at hi
      have hpow : 2 ^ i ≤ z := (Nat.le_log2 hz0).mp (by
        simp only [bitLength, if_neg hz0] at hi; omega)
      have hq := Nat.div_le_self z (2 ^ i)
      have hr := Nat.mod_le z (2 ^ i)
      have hs := Nat.div_le_self (z / 2 ^ i) 2
      refine ⟨2 ^ i, by omega, z / 2 ^ i, by omega, z % 2 ^ i, by omega,
        z / 2 ^ i / 2, by omega, rfl, ?_, ?_, ?_⟩
      · have := Nat.div_add_mod z (2 ^ i)
        simpa only [Nat.mul_comm] using this.symm
      · have := Nat.mod_lt z (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ i)
        omega
      · rw [hb]
        exact (Nat.div_add_mod (z / 2 ^ i) 2).symm

theorem bit_truth (z i b : ATerm) (ρ : NEnv) :
    (bit z i b).truth ρ ↔ b.eval ρ = z.eval ρ / 2 ^ i.eval ρ % 2 := by
  let ts := (2 * z + 2) :: [z, i, b]
  let s := fresh ts
  have hz (σ : NEnv) (v n : Nat) (hv : s ≤ v) : z.eval (σ.set v n) = z.eval σ :=
    eval_set_ge_fresh (by simp [ts] : z ∈ ts) σ v n hv
  have hi (σ : NEnv) (v n : Nat) (hv : s ≤ v) : i.eval (σ.set v n) = i.eval σ :=
    eval_set_ge_fresh (by simp [ts] : i ∈ ts) σ v n hv
  have hb (σ : NEnv) (v n : Nat) (hv : s ≤ v) : b.eval (σ.set v n) = b.eval σ :=
    eval_set_ge_fresh (by simp [ts] : b ∈ ts) σ v n hv
  simp only [bit, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    pow2_truth, Formula.lt, ATerm.eval, NEnv.set_same]
  change (b.eval ρ ≤ 1 ∧ ((bitLength (z.eval ρ) ≤ i.eval ρ ∧ b.eval ρ = 0) ∨
    ∃ p, p ≤ 2 * z.eval (ρ.set s p) + 2 ∧
    ∃ q, q ≤ 2 * z.eval ((ρ.set s p).set (s + 1) q) + 2 ∧
    ∃ r, r ≤ 2 * z.eval (((ρ.set s p).set (s + 1) q).set (s + 2) r) + 2 ∧
    ∃ a, a ≤ 2 * z.eval ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) + 2 ∧
      ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) s =
        2 ^ i.eval ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) ∧
      z.eval ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) =
        ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) (s + 1) *
        ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) s +
        ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) (s + 2) ∧
      ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) (s + 2) + 1 ≤
        ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) s ∧
      ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a) (s + 1) =
        2 * a + b.eval ((((ρ.set s p).set (s + 1) q).set (s + 2) r).set (s + 3) a))) ↔ _
  simp (disch := omega) only [hz, hi, hb]
  simp (disch := omega) only [NEnv.set, if_neg]
  simp only [ite_true]
  exact bit_certificate_iff _ _ _

theorem field_certificate_iff (z i d v : Nat) :
    (∃ p, p ≤ 2 * z + 2 ∧ ∃ q, q ≤ 2 * z + 2 ∧
      ∃ h, h ≤ 2 * z + 2 ∧ ∃ r, r ≤ 2 * z + 2 ∧
      p = 2 ^ (i * d) ∧ q = 2 ^ d ∧
      z = (h * q + v) * p + r ∧ r + 1 ≤ p ∧ v + 1 ≤ q) ↔
    2 ^ (i * d) ≤ 2 * z + 2 ∧ 2 ^ d ≤ 2 * z + 2 ∧
      v = z / 2 ^ (i * d) % 2 ^ d := by
  constructor
  · rintro ⟨p, hp, q, hq, h, _, r, _, rfl, rfl, hz, hr, hv⟩
    refine ⟨hp, hq, ?_⟩
    rw [quotient_of_decomposition (Nat.pow_pos (by decide)) hz (by omega)]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show v < 2 ^ d by omega)]
  · rintro ⟨hp, hq, hv⟩
    have ha := Nat.div_le_self z (2 ^ (i * d))
    have hh := Nat.div_le_self (z / 2 ^ (i * d)) (2 ^ d)
    have hr := Nat.mod_le z (2 ^ (i * d))
    refine ⟨2 ^ (i * d), hp, 2 ^ d, hq, z / 2 ^ (i * d) / 2 ^ d, by omega,
      z % 2 ^ (i * d), by omega, rfl, rfl, ?_, ?_, ?_⟩
    · have he : z / 2 ^ (i * d) = z / 2 ^ (i * d) / 2 ^ d * 2 ^ d + v := by
        rw [hv]
        simpa only [Nat.mul_comm] using (Nat.div_add_mod (z / 2 ^ (i * d)) (2 ^ d)).symm
      have hz := (Nat.div_add_mod z (2 ^ (i * d))).symm
      rw [he] at hz
      simpa only [Nat.mul_comm] using hz
    · have := Nat.mod_lt z (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (i * d))
      omega
    · have := Nat.mod_lt (z / 2 ^ (i * d)) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ d)
      omega

/-- Exact graph meaning, including both certificate-coverage conditions. -/
theorem field_truth (z i d v : ATerm) (ρ : NEnv) :
    (field z i d v).truth ρ ↔
      2 ^ (i.eval ρ * d.eval ρ) ≤ 2 * z.eval ρ + 2 ∧
      2 ^ d.eval ρ ≤ 2 * z.eval ρ + 2 ∧
      v.eval ρ = z.eval ρ / 2 ^ (i.eval ρ * d.eval ρ) % 2 ^ d.eval ρ := by
  let ts := (2 * z + 2) :: [z, i, d, v]
  let s := fresh ts
  have hz (σ : NEnv) (w n : Nat) (hw : s ≤ w) : z.eval (σ.set w n) = z.eval σ :=
    eval_set_ge_fresh (by simp [ts] : z ∈ ts) σ w n hw
  have hi (σ : NEnv) (w n : Nat) (hw : s ≤ w) : i.eval (σ.set w n) = i.eval σ :=
    eval_set_ge_fresh (by simp [ts] : i ∈ ts) σ w n hw
  have hd (σ : NEnv) (w n : Nat) (hw : s ≤ w) : d.eval (σ.set w n) = d.eval σ :=
    eval_set_ge_fresh (by simp [ts] : d ∈ ts) σ w n hw
  have hv (σ : NEnv) (w n : Nat) (hw : s ≤ w) : v.eval (σ.set w n) = v.eval σ :=
    eval_set_ge_fresh (by simp [ts] : v ∈ ts) σ w n hw
  dsimp only [s, ts] at hz hi hd hv
  simp only [field, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    pow2_truth, Formula.lt, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hz, hi, hd, hv]
  simp (disch := omega) only [NEnv.set, if_neg]
  simp only [ite_true]
  exact field_certificate_iff _ _ _ _

end PNP.Intuitionistic.SATArithmetic
