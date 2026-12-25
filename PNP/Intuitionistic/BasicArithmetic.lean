import PNP.Intuitionistic.QuantifierFree
import PNP.Intuitionistic.FeasibleLength

/-! The twenty-one BASIC schemas of Cook--Urquhart, Section 1,
"Functional Interpretations of Feasibly Constructive Arithmetic" (1993),
printed pages 9--10 of the author manuscript. Successor is written `x + 1`.
Every schema is explicit finite syntax; arbitrary term instances are allowed.
Their standard truth and uniform realizability are proved, not assumed.
-/
namespace PNP.Intuitionistic

namespace BasicArithmetic

local infix:50 " ≐ " => Formula.eq
local infix:50 " ≼ " => Formula.le
local infixr:35 " ⋏ " => Formula.conj
local infixr:30 " ⋎ " => Formula.disj
local infixr:25 " ⟹ " => Formula.imp

inductive Basic : Formula → Prop where
  | succ_ne (x) : Basic ((x ≐ x + 1) ⟹ Formula.bot)
  | zero_le (x) : Basic (0 ≼ x)
  | le_cases (x y) : Basic ((x ≼ y) ⟹ ((x ≐ y) ⋎ (x + 1 ≼ y)))
  | le_trans (x y z) : Basic (((x ≼ y) ⋏ (y ≼ z)) ⟹ (x ≼ z))
  | le_antisymm (x y) : Basic (((x ≼ y) ⋏ (y ≼ x)) ⟹ (x ≐ y))
  | le_total (x y) : Basic ((x ≼ y) ⋎ (y ≼ x))
  | len_zero : Basic (.len 0 ≐ 0)
  | len_double (x) : Basic ((1 ≼ x) ⟹ (.len (2 * x) ≐ .len x + 1))
  | len_odd (x) : Basic (.len (2 * x + 1) ≐ .len x + 1)
  | len_mono (x y) : Basic ((x ≼ y) ⟹ (.len x ≼ .len y))
  | len_smash (x y) : Basic (.len (.smash x y) ≐ .len x * .len y + 1)
  | smash_one : Basic (.smash 1 1 ≐ 2)
  | smash_comm (x y) : Basic (.smash x y ≐ .smash y x)
  | smash_split (x y u v) : Basic
      ((.len x ≐ .len u + .len v) ⟹ (.smash x y ≐ .smash u y * .smash v y))
  | add_zero (x) : Basic (x + 0 ≐ x)
  | add_succ (x y) : Basic (x + (y + 1) ≐ (x + y) + 1)
  | add_assoc (x y z) : Basic ((x + y) + z ≐ x + (y + z))
  | add_le_cancel (x y z) : Basic (Formula.iff (x + y ≼ x + z) (y ≼ z))
  | mul_one (x) : Basic (x * 1 ≐ x)
  | mul_add (x y z) : Basic (x * (y + z) ≐ x * y + x * z)
  | binary_cases (x) : Basic
      ((x ≐ .half x + .half x) ⋎ (x ≐ (.half x + .half x) + 1))

theorem Basic.qf {A : Formula} (h : Basic A) : A.isQF = true := by
  cases h <;> rfl

theorem bitLength_double (n : Nat) (hn : n ≠ 0) :
    bitLength (2 * n) = bitLength n + 1 := by
  have h2 : 2 * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn))
  simp only [bitLength, if_neg hn, if_neg h2, Nat.log2_two_mul hn]

theorem bitLength_odd (n : Nat) : bitLength (2 * n + 1) = bitLength n + 1 := by
  by_cases hn : n = 0
  · subst n; decide
  · have hl := bitLength_mono (show 2 * n ≤ 2 * n + 1 by omega)
    rw [bitLength_double n hn] at hl
    apply Nat.le_antisymm _ hl
    apply bitLength_le_of_lt_pow
    rw [Nat.pow_succ]
    have := lt_two_pow_bitLength n
    omega

theorem Basic.truth {A : Formula} (h : Basic A) (ρ : NEnv) : A.truth ρ := by
  cases h with
  | succ_ne x =>
      change x.eval ρ = x.eval ρ + 1 → (0 : Nat) = 1
      omega
  | zero_le x => exact Nat.zero_le _
  | le_cases x y =>
      change x.eval ρ ≤ y.eval ρ → x.eval ρ = y.eval ρ ∨ x.eval ρ + 1 ≤ y.eval ρ
      omega
  | le_trans x y z => exact fun h => Nat.le_trans h.1 h.2
  | le_antisymm x y => exact fun h => Nat.le_antisymm h.1 h.2
  | le_total x y => exact Nat.le_total _ _
  | len_zero => rfl
  | len_double x => exact fun hx => bitLength_double _ (by change 1 ≤ x.eval ρ at hx; omega)
  | len_odd x => exact bitLength_odd _
  | len_mono x y => exact bitLength_mono
  | len_smash x y => exact bitLength_two_pow _
  | smash_one => rfl
  | smash_comm x y =>
      change 2 ^ (bitLength (x.eval ρ) * bitLength (y.eval ρ)) =
        2 ^ (bitLength (y.eval ρ) * bitLength (x.eval ρ))
      rw [Nat.mul_comm]
  | smash_split x y u v =>
      intro hx
      change bitLength (x.eval ρ) = bitLength (u.eval ρ) + bitLength (v.eval ρ) at hx
      change 2 ^ (bitLength (x.eval ρ) * bitLength (y.eval ρ)) =
        2 ^ (bitLength (u.eval ρ) * bitLength (y.eval ρ)) *
          2 ^ (bitLength (v.eval ρ) * bitLength (y.eval ρ))
      rw [hx, Nat.add_mul, Nat.pow_add]
  | add_zero x => exact Nat.add_zero _
  | add_succ x y => exact (Nat.add_assoc _ _ _).symm
  | add_assoc x y z => exact Nat.add_assoc _ _ _
  | add_le_cancel x y z =>
      change (x.eval ρ + y.eval ρ ≤ x.eval ρ + z.eval ρ → y.eval ρ ≤ z.eval ρ) ∧
        (y.eval ρ ≤ z.eval ρ → x.eval ρ + y.eval ρ ≤ x.eval ρ + z.eval ρ)
      omega
  | mul_one x => exact Nat.mul_one _
  | mul_add x y z => exact Nat.mul_add _ _ _
  | binary_cases x =>
      change x.eval ρ = x.eval ρ / 2 + x.eval ρ / 2 ∨
        x.eval ρ = (x.eval ρ / 2 + x.eval ρ / 2) + 1
      have := Nat.mod_add_div (x.eval ρ) 2
      have := Nat.mod_lt (x.eval ρ) (by decide : 0 < 2)
      omega

theorem Basic.uniform {A : Formula} (h : Basic A) : Uniform A :=
  A.qf_uniform h.qf h.truth

/-- The complete BASIC fragment, with no unproved arithmetic-realizer premise. -/
theorem basic_sound (ρ : NEnv) : DerivationSound (Deduction Basic) ρ :=
  Deduction.sound (fun _ h => h.uniform) ρ

end BasicArithmetic
end PNP.Intuitionistic
