import PaperIVPrimeSupply1079
namespace ATG.PaperIVPrimeSupply1079
open Finset BigOperators
/-! Actual recursive CRT reconstruction, using the explicit small-prime list
and Mathlib's natural-number extended-Euclidean CRT representative.
The interface takes a finite residue function. No factoring of an enormous
number or search for a satisfying assignment is performed by this step. -/

def oddPrimeList (n : ℕ) : List ℕ :=
  (List.range (primeBound n+1)).filter fun p => decide (Nat.Prime p ∧ p ≠ 2)

theorem oddPrimeList_membership (n p : ℕ) :
    p ∈ oddPrimeList n ↔ p ∈ (primesLE (primeBound n)).erase 2 := by
  simp [oddPrimeList,primesLE,List.mem_filter,and_assoc,and_left_comm,and_comm]

theorem oddPrimeList_nodup (n : ℕ) : (oddPrimeList n).Nodup :=
  (List.nodup_range).filter _

theorem oddPrimeList_product (n : ℕ) : (oddPrimeList n).prod = oddPrimeProd (primeBound n) := by
  have he : (oddPrimeList n).toFinset = (primesLE (primeBound n)).erase 2 := by
    ext p
    rw [List.mem_toFinset,oddPrimeList_membership]
  unfold oddPrimeProd
  rw [← he,List.prod_toFinset _ (oddPrimeList_nodup n)]
  simp

def crtList : List ℕ → (ℕ → ℕ) → ℕ
  | [],_ => 0
  | p::ps,r => if hc : p.Coprime ps.prod then
       (Nat.chineseRemainder hc (r p) (crtList ps r)).val else 0

theorem primeList_prod_pos (l : List ℕ) (hp : ∀ p∈l,Nat.Prime p) : 0<l.prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (hp p (by simp)).pos (ih fun q hq => hp q (by simp [hq]))

theorem crtList_spec (l : List ℕ) (r : ℕ → ℕ) (hn : l.Nodup)
    (hp : ∀ p∈l,Nat.Prime p) :
    crtList l r < l.prod ∧ ∀ p∈l, crtList l r ≡ r p [MOD p] := by
  induction l with
  | nil => simp [crtList]
  | cons p ps ih =>
    have hprime := hp p (by simp)
    have hnodup := List.nodup_cons.mp hn
    have hrest : ∀ q∈ps,Nat.Prime q := fun q hq => hp q (by simp [hq])
    have hco : p.Coprime ps.prod :=
      Nat.coprime_list_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hprime (hrest q hq)).mpr
          (fun he => hnodup.1 (he.symm ▸ hq))
    have his := ih hnodup.2 hrest
    simp only [crtList,dif_pos hco,List.prod_cons]
    refine ⟨Nat.chineseRemainder_lt_mul hco _ _ hprime.ne_zero
      (Nat.ne_of_gt (primeList_prod_pos ps hrest)),?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.chineseRemainder hco (r q) (crtList ps r)).property.1
    · have hmod := (Nat.chineseRemainder hco (r p) (crtList ps r)).property.2
      exact (hmod.of_dvd (List.dvd_prod hq)).trans (his.2 q hq)

/-- Explicit finite CRT representative equals any bounded satisfying-count
integer having the supplied residues; the required theorem on the supply
of odd primes is independent of any analytic prime-counting conjecture. -/
theorem crtList_recovers_count (n a : ℕ) (ha : a≤2^n) (r : ℕ→ℕ)
    (hr : ∀ p∈oddPrimeList n, r p = a%p) :
    crtList (oddPrimeList n) r = a := by
  let l := oddPrimeList n
  have hp : ∀ p∈l,Nat.Prime p := by
    intro p h
    have hm := (oddPrimeList_membership n p).mp h
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
  have hspec := crtList_spec l r (oddPrimeList_nodup n) hp
  let s := (primesLE (primeBound n)).erase 2
  have hmods : ∀ p∈s, crtList l r ≡ a [MOD p] := by
    intro p h
    have hm := (oddPrimeList_membership n p).mpr h
    have hmod := hspec.2 p hm
    rw [hr p hm] at hmod
    exact hmod.trans (Nat.mod_modEq a p)
  have hpr : ∀ p∈s,Nat.Prime p := fun p h => hp p ((oddPrimeList_membership n p).mpr h)
  have hmod := prime_modEq_product s (crtList l r) a hpr hmods
  have hpEq : l.prod = ∏ p∈s,p := oddPrimeList_product n
  have ha' : a < ∏ p∈s,p := ha.trans_lt (odd_prime_product_large n)
  exact hmod.eq_of_lt_of_lt (hpEq ▸ hspec.1) ha'

#print axioms oddPrimeList_membership
#print axioms oddPrimeList_nodup
#print axioms oddPrimeList_product
#print axioms primeList_prod_pos
#print axioms crtList_spec
#print axioms crtList_recovers_count
end ATG.PaperIVPrimeSupply1079
