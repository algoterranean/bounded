import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
namespace RootColor3004

theorem gcd_split {p q x : Nat} (hp : p.Prime) (hq : 0 < q)
    (hd : p ∣ x) (hn : ¬ q ∣ x) :
    1 < Nat.gcd x (p*q) ∧ Nat.gcd x (p*q) < p*q := by
  have ha : p ∣ Nat.gcd x (p*q) := Nat.dvd_gcd hd (Nat.dvd_mul_right p q)
  have hN : 0 < p*q := Nat.mul_pos hp.pos hq
  have hg : 0 < Nat.gcd x (p*q) := Nat.gcd_pos_of_pos_right _ hN
  have hge : p ≤ Nat.gcd x (p*q) := Nat.le_of_dvd hg ha
  have hle : Nat.gcd x (p*q) ≤ p*q := Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)
  refine ⟨lt_of_lt_of_le hp.one_lt hge, lt_of_le_of_ne hle ?_⟩
  intro he
  have hdvd := Nat.gcd_dvd_left x (p*q)
  rw [he] at hdvd
  exact hn (dvd_trans (Nat.dvd_mul_left q p) hdvd)

theorem root_sign {p x : Nat} (hp : p.Prime) (hx : 1 ≤ x)
    (hd : p ∣ x*x-1) : p ∣ x-1 ∨ p ∣ x+1 := by
  have he : (x-1)*(x+1) = x*x-1 := by
    have h := Nat.sub_add_cancel hx
    have h2 : 1 ≤ x*x := Nat.mul_pos (by omega) (by omega)
    have h3 := Nat.sub_add_cancel h2
    nlinarith
  rw [← he] at hd
  exact hp.dvd_mul.mp hd

theorem root_split {p q x : Nat} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hx : 1 ≤ x) (hbound : x < p*q)
    (hd : p*q ∣ x*x-1) (h1 : x ≠ 1) (h2 : x ≠ p*q-1) :
    1 < Nat.gcd (x-1) (p*q) ∧ Nat.gcd (x-1) (p*q) < p*q := by
  have dp : p ∣ x*x-1 := dvd_trans (Nat.dvd_mul_right p q) hd
  have dq : q ∣ x*x-1 := dvd_trans (Nat.dvd_mul_left q p) hd
  have cop := (Nat.coprime_primes hp hq).mpr hne
  by_cases ap : p ∣ x-1 <;> by_cases aq : q ∣ x-1
  · have dd := cop.mul_dvd_of_dvd_of_dvd ap aq
    have hh : 0 < x-1 := by omega
    have le := Nat.le_of_dvd hh dd
    omega
  · exact gcd_split hp hq.pos ap aq
  · rw [Nat.mul_comm p q]
    exact gcd_split hq hp.pos aq ap
  · have pp := (root_sign hp hx dp).resolve_left ap
    have qq := (root_sign hq hx dq).resolve_left aq
    have dd := cop.mul_dvd_of_dvd_of_dvd pp qq
    have le := Nat.le_of_dvd (Nat.succ_pos x) dd
    omega

#print axioms gcd_split
#print axioms root_sign
#print axioms root_split
end RootColor3004
