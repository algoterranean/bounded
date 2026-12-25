import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! PI977/PI1016: actual 2-primary degree lower bound for finite-field roots
of X^(2^n)-2 or X^(2^n)-3 in characteristic 5. No finite-field
irreducibility theorem or model-theoretic assumption is introduced. -/
namespace ATG.FivePowerDegree

theorem five_minus_one_multiplicity :
    emultiplicity (2 : Int) ((5 : Int)-1) = (2 : ENat) := by
  apply emultiplicity_eq_coe.mpr
  constructor <;> norm_num

theorem five_pow_multiplicity (d : Nat) :
    emultiplicity (2 : Int) ((5 : Int)^d-1) =
      (2 : ENat) + emultiplicity (2 : Int) (d : Int) := by
  have hm := Int.two_pow_sub_pow' (x:=5) (y:=1) d (by norm_num) (by norm_num)
  rw [one_pow, five_minus_one_multiplicity] at hm
  exact hm

theorem two_pow_dvd_exponent (d k : Nat)
    (h : (2 : Nat)^(k+2) ∣ 5^d-1) : (2 : Nat)^k ∣ d := by
  have hI : (2 : Int)^(k+2) ∣ ((5^d-1 : Nat) : Int) := by exact_mod_cast h
  rw [Nat.cast_sub (Nat.one_le_pow' d 4)] at hI
  push_cast at hI
  have hl := pow_dvd_iff_le_emultiplicity.mp hI
  rw [five_pow_multiplicity, Nat.cast_add] at hl
  have hl' : (2 : ENat)+(k : ENat) ≤ (2 : ENat)+emultiplicity (2 : Int) (d : Int) := by
    simpa [add_comm] using hl
  have hk := (ENat.add_le_add_iff_left (by simp : (2 : ENat) ≠ ⊤)).mp hl'
  have hd : (2 : Int)^k ∣ (d : Int) := pow_dvd_iff_le_emultiplicity.mpr hk
  exact_mod_cast hd

section Field
variable {K : Type*} [Field K] [CharP K 5]

theorem two_square_ne_one : (2 : K)^2 ≠ 1 := by
  intro h
  have hthree : (3 : K) = 0 := by
    have h' : (2 : K)^2 - 1 = 0 := sub_eq_zero.mpr h
    convert h' using 1; ring
  exact (by decide : ¬(5 : Nat) ∣ 3) ((CharP.cast_eq_zero_iff K 5 3).mp hthree)

theorem three_square_ne_one : (3 : K)^2 ≠ 1 := by
  intro h
  have h5 : (5 : K) = 0 := CharP.cast_eq_zero K 5
  have hthree : (3 : K) = 0 := by
    have h' : (3 : K)^2 - 1 = 0 := sub_eq_zero.mpr h
    calc
      (3 : K) = ((3 : K)^2-1)-5 := by ring
      _ = 0 := by rw [h',h5,sub_self]
  exact (by decide : ¬(5 : Nat) ∣ 3) ((CharP.cast_eq_zero_iff K 5 3).mp hthree)

theorem two_four : (2 : K)^4 = 1 := by
  calc
    (2 : K)^4 = 1+3*5 := by ring
    _ = 1 := by
      have hz : (5:K)=0 := CharP.cast_eq_zero K 5
      rw [hz,mul_zero,add_zero]

theorem three_four : (3 : K)^4 = 1 := by
  calc
    (3 : K)^4 = 1+16*5 := by ring
    _ = 1 := by
      have hz : (5:K)=0 := CharP.cast_eq_zero K 5
      rw [hz,mul_zero,add_zero]

omit [CharP K 5] in
/-- Exact multiplicative order of the root of either primitive F5 binomial. -/
theorem root_order {r a : K} (n : Nat) (h : r^(2^n)=a)
    (h2 : a^2≠1) (h4 : a^4=1) : orderOf r=2^(n+2) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hnot : ¬ r^(2^(n+1))=1 := by
    rw [pow_succ,pow_mul,h]
    exact h2
  have hfin : r^(2^((n+1)+1))=1 := by
    have hh : 2^((n+1)+1) = 2^n*4 := by rw [pow_succ,pow_succ]; omega
    rw [hh,pow_mul,h,h4]
  exact orderOf_eq_prime_pow hnot hfin

theorem two_root_order {r : K} (n : Nat) (h : r^(2^n)=2) :
    orderOf r=2^(n+2) :=
  root_order n h two_square_ne_one two_four

theorem three_root_order {r : K} (n : Nat) (h : r^(2^n)=3) :
    orderOf r=2^(n+2) :=
  root_order n h three_square_ne_one three_four

omit [CharP K 5] in
/-- With actual finite cardinal 5^d, the degree d is divisible by 2^n.
The hypotheses explicitly describe a genuine finite field, not an
unverified symbolic presentation. -/
theorem root_degree_dvd [Fintype K] {r : K} (n d : Nat)
    (hc : Fintype.card K=5^d) (ho : orderOf r=2^(n+2)) :
    2^n ∣ d := by
  have hr : r≠0 := by
    intro hz
    subst r
    have hh := pow_orderOf_eq_one (0 : K)
    rw [ho,zero_pow (by positivity : 2^ (n+2) ≠ 0)] at hh
    exact zero_ne_one hh
  have hp := FiniteField.pow_card_sub_one_eq_one r hr
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [ho,hc] at hd
  exact two_pow_dvd_exponent d n hd

theorem two_root_degree_dvd [Fintype K] {r : K} (n d : Nat)
    (hc : Fintype.card K=5^d) (h : r^(2^n)=2) :
    2^n ∣ d := root_degree_dvd n d hc (two_root_order n h)

theorem three_root_degree_dvd [Fintype K] {r : K} (n d : Nat)
    (hc : Fintype.card K=5^d) (h : r^(2^n)=3) :
    2^n ∣ d := root_degree_dvd n d hc (three_root_order n h)
end Field

#print axioms five_minus_one_multiplicity
#print axioms five_pow_multiplicity
#print axioms two_pow_dvd_exponent
#print axioms two_square_ne_one
#print axioms three_square_ne_one
#print axioms two_four
#print axioms three_four
#print axioms root_order
#print axioms two_root_order
#print axioms three_root_order
#print axioms root_degree_dvd
#print axioms two_root_degree_dvd
#print axioms three_root_degree_dvd
end ATG.FivePowerDegree
