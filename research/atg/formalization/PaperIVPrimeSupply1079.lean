import PaperIVCNFQuotient1078
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
namespace ATG.PaperIVPrimeSupply1079
open Finset BigOperators
/-! An elementary explicit polynomial bound on the prime supply for
recovering a binary satisfying-assignment count. No prime number theorem
or unverified asymptotic estimate. -/

def primesLE (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter Nat.Prime
def primeProd (B : ℕ) : ℕ := ∏ p ∈ primesLE B, p
def oddPrimeProd (B : ℕ) : ℕ := ∏ p ∈ (primesLE B).erase 2, p

theorem central_ge (K : ℕ) : 2^K ≤ Nat.centralBinom K := by
  induction K with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<k+1)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    calc
      (k+1)*(2^k*2) ≤ (k+1)*(Nat.centralBinom k*2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = (2*(k+1))*Nat.centralBinom k := by ring
      _ ≤ 2*(2*k+1)*Nat.centralBinom k := by
        apply Nat.mul_le_mul_right
        omega

theorem central_le_primeProd_power {K h : ℕ} (hK : 0<K) (hB : 2*K ≤ 2^h) :
    Nat.centralBinom K ≤ primeProd (2*K)^h := by
  have hf : Nat.centralBinom K = ∏ p ∈ primesLE (2*K), p^(Nat.centralBinom K).factorization p := by
    calc
      _ = ∏ p ∈ Finset.range (2*K+1), p^(Nat.centralBinom K).factorization p := (Nat.prod_pow_factorization_centralBinom K).symm
      _ = _ := by
        symm
        unfold primesLE
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have hn : ¬p.Prime := fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
        simp [Nat.factorization_eq_zero_of_not_prime _ hn]
  rw [hf,primeProd,← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hen : p^(Nat.centralBinom K).factorization p ≤ 2*K :=
    Nat.pow_factorization_choose_le (by omega : 0<2*K)
  have hph : 2^h ≤ p^h := Nat.pow_le_pow_left hprime.two_le _
  have hexp := (Nat.pow_le_pow_iff_right hprime.one_lt).mp (hen.trans (hB.trans hph))
  exact Nat.pow_le_pow_right hprime.pos hexp

theorem factor_two {B : ℕ} (hB : 2≤B) :
    primeProd B = 2 * oddPrimeProd B := by
  unfold primeProd oddPrimeProd
  have hmem : 2∈primesLE B := by
    simp [primesLE,Nat.prime_two]
    omega
  exact (Finset.mul_prod_erase _ (fun x => x) hmem).symm

/-- Polynomial numeric cutoff for distinct odd primes, chosen with
ample slack to make every inequality elementary and exact. -/
def primeBound (n : ℕ) : ℕ := 64*(n+2)^2

theorem odd_prime_product_large (n : ℕ) :
    2^n < oddPrimeProd (primeBound n) := by
  let t := n+2
  let K := 32*t^2
  let h := 16*t
  have hK : 0<K := by dsimp [K,t]; positivity
  have hB : 2*K = primeBound n := by simp [K,t,primeBound]; ring
  have hpow : 2*K ≤ 2^h := by
    have hlt : 8*t < 2^(8*t) := Nat.lt_two_pow_self
    have hs : (8*t)^2 ≤ (2^(8*t))^2 := Nat.pow_le_pow_left hlt.le _
    have he : (2:ℕ)^(8*t*2) = (2^(8*t))^2 := by rw [pow_mul]
    have hmul : 8*t*2=h := by simp [h]; ring
    rw [hmul] at he
    calc
      2*K = 64*t^2 := by simp [K]; ring
      _ = (8*t)^2 := by ring
      _ ≤ (2^(8*t))^2 := hs
      _ = 2^h := he.symm
  by_contra! hsmall
  have hsmall' : oddPrimeProd (2*K) ≤ 2^n := by rwa [hB]
  have h2 : 2≤2*K := by omega
  have hsmallfull : primeProd (2*K) ≤ 2^(n+1) := by
    rw [factor_two h2,pow_succ]
    exact (Nat.mul_le_mul_left _ hsmall').trans (by rw [Nat.mul_comm])
  have hcentral := (central_ge K).trans
    ((central_le_primeProd_power hK hpow).trans (Nat.pow_le_pow_left hsmallfull _))
  rw [←pow_mul] at hcentral
  have hupper := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hcentral
  dsimp [K,h,t] at hupper
  nlinarith

/-- Congruence at each distinct prime entails congruence at their product. -/
theorem prime_modEq_product (s : Finset ℕ) (a b : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p)
    (hr : ∀ p ∈ s, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ s, p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hnot ih =>
    have hprime : Nat.Prime p := hp p (by simp)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ s,q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hprime (hs q hq)).mpr (fun he => hnot (he.symm ▸ hq))
    rw [Finset.prod_insert hnot]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨hr p (by simp), ih hs (fun q hq => hr q (Finset.mem_insert_of_mem hq))⟩

/-- Exact CRT uniqueness for counts in [0,2^n], using the explicit odd
prime set up to 64(n+2)^2. This is a uniqueness property of the residues;
polynomial-time runtime accounting remains a separate ordinary argument. -/
theorem count_recovered (n a b : ℕ) (ha : a≤2^n) (hb : b≤2^n)
    (hr : ∀ p∈(primesLE (primeBound n)).erase 2, a%p=b%p) :
    a=b := by
  let s := (primesLE (primeBound n)).erase 2
  have hp : ∀ p∈s,Nat.Prime p := by
    intro p h
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have h := prime_modEq_product s a b hp hr
  have hlt := odd_prime_product_large n
  exact h.eq_of_lt_of_lt (ha.trans_lt hlt) (hb.trans_lt hlt)

#print axioms central_ge
#print axioms central_le_primeProd_power
#print axioms factor_two
#print axioms odd_prime_product_large
#print axioms prime_modEq_product
#print axioms count_recovered
end ATG.PaperIVPrimeSupply1079
