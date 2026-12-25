import PaperIVSeries1078Decimal

/-! The ultra-Liouville schedule of E945, with literal numerator and
denominator recurrence and a super-exponential agreement horizon
proved by elementary integer estimates rather than asymptotic notation. -/
namespace ATG.PaperIVSeries1078

def ultraExp : Nat → Nat
  | 0 => 1
  | j+1 => 10^(10^(ultraExp j))

def ultraDen (j : Nat) : Nat := 10^(ultraExp j)

def ultraNum : Nat → Nat
  | 0 => 1
  | j+1 => ultraNum j * 10^(ultraExp (j+1)-ultraExp j)+1

theorem ultra_exp_strict (j : Nat) : ultraExp j < ultraExp (j+1) := by
  change ultraExp j < 10^(10^ultraExp j)
  exact lt_trans (Nat.lt_pow_self (by decide : 1 < 10))
    (Nat.lt_pow_self (by decide : 1 < 10))

theorem ultra_exp_ge_stage (j : Nat) : j+1 ≤ ultraExp j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hj := ultra_exp_strict j
    omega

theorem ultra_den_pos (j : Nat) : 0 < ultraDen j := by
  unfold ultraDen
  positivity

theorem ultra_den_ge_ten (j : Nat) : 10 ≤ ultraDen j := by
  have h := ultra_exp_ge_stage j
  change 10^1 ≤ 10^ultraExp j
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ultra_den_step (j : Nat) :
    ultraDen (j+1) = ultraDen j * 10^(ultraExp (j+1)-ultraExp j) := by
  unfold ultraDen
  rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt (ultra_exp_strict j))]

def ultraSchedule : Schedule where
  p := ultraNum
  q := ultraDen
  positive := ultra_den_pos
  step := by
    intro j
    refine ⟨10^(ultraExp (j+1)-ultraExp j), ?_,ultra_den_step j,rfl⟩
    have hj := ultra_exp_strict j
    have hpow : 10^1 ≤ 10^(ultraExp (j+1)-ultraExp j) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem ultra_exact_horizon (j : Nat) :
    ∀ n ≤ ultraDen (j+1)/(4*ultraDen j)-1,
      mechanicalWord ultraSchedule.slope n =
        ATG.PaperIVSeries1077.ratWord (ultraNum j) (ultraDen j) n :=
  ultraSchedule.slope_exact_horizon j

/-- Elementary domination of a square by a decimal exponential. -/
theorem square_le_decimal_pow (e : Nat) : e^2 ≤ 10^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases he : e = 0
    · subst e; decide
    · have hpos : 1 ≤ e := by omega
      calc
        (e+1)^2 ≤ 4*e^2 := by nlinarith
        _ ≤ 4*10^e := Nat.mul_le_mul_left _ ih
        _ ≤ 10^(e+1) := by rw [pow_succ]; omega

/-- Degree c dense-code power is dwarfed by the next decimal exponent.
For q=10^e and e≥c+1, q^c ≤10^(q-1). -/
theorem ultra_power_le (j c : Nat) (he : c+1 ≤ ultraExp j) :
    ultraDen j^c ≤ 10^(ultraDen j-1) := by
  have hj : 1 ≤ ultraExp j := by omega
  have hsq := square_le_decimal_pow (ultraExp j)
  have hprod : ultraExp j*c + 1 ≤ ultraDen j := by
    unfold ultraDen
    calc
      ultraExp j*c + 1 ≤ ultraExp j^2 := by
        have hmul := Nat.mul_le_mul_left (ultraExp j) he
        rw [Nat.mul_add, mul_one, ← pow_two] at hmul
        omega
      _ ≤ _ := hsq
  unfold ultraDen
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    change ultraExp j*c ≤ ultraDen j-1
    omega)

/-- The next exponent provides ample room for both the old denominator
exponent and a binary horizon exponent. -/
theorem ultra_next_exp_bound (j c : Nat) (he : c+1 ≤ ultraExp j) :
    ultraExp j + ultraDen j^c + 2 ≤ ultraExp (j+1) := by
  have hq := ultra_den_ge_ten j
  have hp := ultra_power_le j c he
  have hsmall : ultraExp j ≤ 10^(ultraDen j-1) := by
    calc
      ultraExp j ≤ ultraDen j := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 10))
      _ ≤ 10^(ultraDen j-1) := by
        have hx : ultraDen j-1 < 10^(ultraDen j-1) := Nat.lt_pow_self (by decide : 1 < 10)
        omega
  have ht : 2 ≤ 10^(ultraDen j-1) := by
    have hpow : 10^1 ≤ 10^(ultraDen j-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnext : ultraExp (j+1) = 10^(ultraDen j-1)*10 := by
    change 10^(ultraDen j) = _
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ultraDen j)]
    rw [pow_succ]
  rw [hnext]
  omega

/-- Concrete binary correctness horizon. For each fixed exponent c and
every j≥c, every index of size ≤2^(q^c) lies inside the exact horizon.
The proof pays the full literal dimension q and does not use a sparse
matrix encoding. -/
theorem ultra_binary_horizon_large (j c : Nat) (hj : c ≤ j) :
    2^(ultraDen j^c) < ultraDen (j+1)/(4*ultraDen j)-1 := by
  let q := ultraDen j
  let e := ultraExp j
  let m := q^c
  have hq : 10 ≤ q := ultra_den_ge_ten j
  have he : c+1 ≤ ultraExp j := le_trans (by omega : c+1 ≤ j+1) (ultra_exp_ge_stage j)
  have hExp : e+m+2 ≤ ultraExp (j+1) := ultra_next_exp_bound j c he
  have hpow : 10^(e+m+2) ≤ ultraDen (j+1) := by
    unfold ultraDen
    exact Nat.pow_le_pow_right (by decide) hExp
  have hpowEq : 10^(e+m+2) = q * 10^m * 100 := by
    rw [pow_add,pow_add]
    rfl
  have hb : 2^m ≤ 10^m := Nat.pow_le_pow_left (by decide : 2 ≤ 10) m
  have hpos : 0 < 2^m := by positivity
  have hcert : (2^m+2)*(4*q) ≤ ultraDen (j+1) := by
    rw [hpowEq] at hpow
    calc
      (2^m+2)*(4*q) ≤ (10^m+2)*(4*q) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q * 10^m * 100 := by nlinarith
      _ ≤ _ := hpow
  have hdiv : 2^m+2 ≤ ultraDen (j+1)/(4*q) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4*q)).mpr hcert
  change 2^m < ultraDen (j+1)/(4*q)-1
  omega

/-- Exact ultra binary agreement with actual rational cycle outputs.
For separately fixed c, the entire interval through 2^(q^c) agrees. -/
theorem ultra_binary_agreement (j c : Nat) (hj : c ≤ j) :
    ∀ n ≤ 2^(ultraDen j^c),
      mechanicalWord ultraSchedule.slope n =
        ATG.PaperIVSeries1077.ratWord (ultraNum j) (ultraDen j) n := by
  intro n hn
  exact ultra_exact_horizon j n (le_trans hn (Nat.le_of_lt (ultra_binary_horizon_large j c hj)))

end ATG.PaperIVSeries1078
