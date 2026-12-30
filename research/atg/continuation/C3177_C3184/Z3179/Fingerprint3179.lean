import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
namespace ATG.Fingerprint3179
open BigOperators

-- Exact divisor formula for one field factor; gcd profile is a sum
-- over positive common divisors, weighted by ordinary Euler totient.
theorem gcd_totient (d e : ℕ) :
    (Nat.gcd d e).divisors.sum Nat.totient = Nat.gcd d e := Nat.sum_totient _

-- The weighted divisor transform is injective from all initial values,
-- via exact triangular comparison (proper divisor is strictly smaller).
def weighted (M : ℕ→ℕ) (j : ℕ) : ℕ :=
    ∑ d ∈ j.divisors, Nat.totient d * M d

theorem divisor_inverse (M N : ℕ→ℕ) (b : ℕ)
    (h : ∀ j, 0<j→j≤b→weighted M j=weighted N j) :
    ∀ j, 0<j→j≤b→M j=N j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hb
    have hm : j∈j.divisors := Nat.mem_divisors.mpr ⟨dvd_refl j,ne_of_gt hj⟩
    have he : (∑ d ∈ j.divisors.erase j, Nat.totient d*M d) =
        ∑ d ∈ j.divisors.erase j,Nat.totient d*N d := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hne,hd⟩:=Finset.mem_erase.mp hd
      have hdiv:=Nat.dvd_of_mem_divisors hd
      have hlt: d<j:=lt_of_le_of_ne (Nat.le_of_dvd hj hdiv) hne
      have hpos : 0<d := Nat.pos_of_ne_zero (fun he=>by
        subst d; exact (ne_of_gt hj) (Nat.zero_dvd.mp hdiv))
      rw [ih d hlt hpos (le_of_lt (lt_of_lt_of_le hlt hb))]
    have hw:=h j hj hb
    unfold weighted at hw
    rw [←Finset.sum_erase_add _ _ hm,←Finset.sum_erase_add _ _ hm,he] at hw
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hj) (Nat.add_left_cancel hw)

-- The total dimension equation replaces the last rank sample, with
-- no loss of exact determination of divisor counts.
theorem last_from_dimension (M N : ℕ→ℕ) (n : ℕ) (hn : 0<n)
    (h : ∀ j,0<j→j<n→M j=N j)
    (ht : (∑ j ∈ Finset.Icc 1 n,Nat.totient j*M j)=
      ∑ j ∈ Finset.Icc 1 n,Nat.totient j*N j) : M n=N n := by
  have hm:n∈Finset.Icc 1 n:=Finset.mem_Icc.mpr ⟨hn,le_refl n⟩
  have he : (∑ j ∈ (Finset.Icc 1 n).erase n,Nat.totient j*M j)=
      ∑ j ∈ (Finset.Icc 1 n).erase n,Nat.totient j*N j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne,hj⟩:=Finset.mem_erase.mp hj
    obtain ⟨hpos,hle⟩:=Finset.mem_Icc.mp hj
    rw [h j hpos (lt_of_le_of_ne hle hne)]
  rw [←Finset.sum_erase_add _ _ hm,←Finset.sum_erase_add _ _ hm,he] at ht
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn) (Nat.add_left_cancel ht)

-- Large-prime-pair collision: if a sampling exponent meets none of
-- the four primes, equal pair sums give same dimension and rank, with
-- the exact same number of scalar factors filling unused dimension.
def pairG (p q fill e : ℕ) : ℕ := Nat.gcd p e+Nat.gcd q e+fill

theorem unhit_pair (p q r s fill e : ℕ)
    (hp:p.Prime)(hq:q.Prime)(hr:r.Prime)(hs:s.Prime)
    (h₁:¬p∣e)(h₂:¬q∣e)(h₃:¬r∣e)(h₄:¬s∣e) :
    pairG p q fill e=pairG r s fill e := by
  unfold pairG
  rw [(hp.coprime_iff_not_dvd.mpr h₁).gcd_eq_one,
      (hq.coprime_iff_not_dvd.mpr h₂).gcd_eq_one,
      (hr.coprime_iff_not_dvd.mpr h₃).gcd_eq_one,
      (hs.coprime_iff_not_dvd.mpr h₄).gcd_eq_one]

-- Each e can hit only boundedly many primes at scale n because their
-- product divides e. Kernel certifies the exact counting implication
-- once the elementary product/divisibility bound is supplied.
theorem hit_count_bound (q n C : ℕ) (hn : 2≤n)
    (h : n^q ≤ n^C) : q≤C := by
  by_contra hnq
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by omega : 1<n) (by omega : C<q))) h

#print axioms gcd_totient
#print axioms divisor_inverse
#print axioms last_from_dimension
#print axioms unhit_pair
#print axioms hit_count_bound
end ATG.Fingerprint3179
