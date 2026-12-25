import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace ATG.PaperIVGeneralDegree1087
open Polynomial
noncomputable section

theorem emult_factor {p n : Nat} (hp : p.Prime) (hn : n ≠ 0) :
    emultiplicity p n = (n.factorization p : ENat) := by
  have h : FiniteMultiplicity p n := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,Nat.pos_of_ne_zero hn⟩
  rw [h.emultiplicity_eq_multiplicity, Nat.multiplicity_eq_factorization hp hn]

theorem lte_factorization {q D p : Nat} (hq : 1<q) (hD : 0<D)
    (hp : p.Prime) (hd : p ∣ q-1) (h4 : p=2 → 4 ∣ q-1) :
    (q^D-1).factorization p = (q-1).factorization p + D.factorization p := by
  have hpn : ¬ p ∣ q := by
    intro h
    have hh := Nat.dvd_sub h hd
    have : q-(q-1)=1 := by omega
    rw [this] at hh
    exact hp.not_dvd_one hh
  have hqn : q-1 ≠ 0 := by omega
  have hpq : 1 < q^D := Nat.one_lt_pow hD.ne' hq
  have hpow : q^D-1 ≠ 0 := by omega
  have h0 : D≠0 := hD.ne'
  have he : emultiplicity p (q^D-1)=emultiplicity p (q-1)+emultiplicity p D := by
    by_cases h2 : p=2
    · subst p
      have hI : (4:ℤ)∣(q:ℤ)-1 := by
        have hh := h4 rfl
        have hh' : (4:ℤ) ∣ ((q-1:Nat):ℤ) := by exact_mod_cast hh
        rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one] at hh'
        exact hh'
      have hoI : ¬(2:ℤ)∣(q:ℤ) := by exact_mod_cast hpn
      have hh := Int.two_pow_sub_pow' (x:=(q:ℤ)) (y:=1) D hI hoI
      rw [one_pow] at hh
      rw [← Int.natCast_emultiplicity,← Int.natCast_emultiplicity,← Int.natCast_emultiplicity]
      simp only [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub (by omega : 1≤q^D),Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
      exact hh
    · simpa using Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two h2) (x:=q) (y:=1) hd hpn D
  rw [emult_factor hp hpow, emult_factor hp hqn, emult_factor hp h0, ← Nat.cast_add] at he
  exact_mod_cast he

/-- Any root of a primitive coefficient has the sum of the prime order
exponents at every prime of M that already divides the base order. -/
theorem root_order_factorization {K : Type*} [Field K] {r a : K}
    {M Q p : Nat} (hM : M≠0) (hQ : Q≠0)
    (hr : r^M=a) (ha : orderOf a=Q) (hO : orderOf r ≠ 0)
    (hp : p.Prime) (hpQ : p∣Q) :
    (orderOf r).factorization p = Q.factorization p + M.factorization p := by
  let O := orderOf r
  have hh : Q=O / Nat.gcd O M := by
    rw [←ha,←hr,orderOf_pow' _ hM]
  have hprod : Q*(Nat.gcd O M)=O := by
    rw [hh,Nat.div_mul_cancel (Nat.gcd_dvd_left O M)]
  have hg : Nat.gcd O M ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hO)).ne'
  have hf := congrArg (fun n:Nat => n.factorization p) hprod
  change (Q*(Nat.gcd O M)).factorization p=O.factorization p at hf
  rw [Nat.factorization_mul hQ hg, Nat.factorization_gcd hO hM] at hf
  simp only [Finsupp.add_apply,Finsupp.inf_apply] at hf
  have hpos := hp.factorization_pos_of_dvd hQ hpQ
  change Q.factorization p + min (O.factorization p) (M.factorization p) = O.factorization p at hf
  have hle : M.factorization p ≤ O.factorization p := by
    by_contra! hbad
    rw [min_eq_left hbad.le] at hf
    omega
  rw [min_eq_right hle] at hf
  exact hf.symm

/-- Extension-degree divisibility from actual finite-field root/order and
all relevant prime-power valuations. -/
theorem root_degree_dvd {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E]
    [Algebra K E] (q M D : Nat) (hq : Fintype.card K=q)
    (hD : 0<D) (hcard : Fintype.card E=q^D) (hM : M≠0)
    (hsupport : ∀ p, p.Prime → p∣M → p∣q-1)
    (h4 : 2∣M → 4∣q-1) (a : K) (ha : orderOf a=q-1)
    (ha0 : a≠0) (r : E) (hr : r^M=algebraMap K E a) : M∣D := by
  have hq1 : 1<q := hq ▸ Fintype.one_lt_card
  have hz : q-1≠0 := by omega
  have hr0 : r≠0 := by
    intro h
    apply ha0
    apply (algebraMap K E).injective
    rw [map_zero,←hr,h,zero_pow hM]
  have hro := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one r hr0)
  rw [hcard] at hro
  have hpow : q^D-1≠0 := by
    have hh : 1<q^D := Nat.one_lt_pow hD.ne' hq1
    omega
  have hO : orderOf r≠0 := (Nat.pos_of_dvd_of_pos hro (Nat.pos_of_ne_zero hpow)).ne'
  have hma : orderOf (algebraMap K E a)=q-1 := by
    exact (orderOf_injective (algebraMap K E).toMonoidHom
      (algebraMap K E).injective a).trans ha
  rw [← Nat.factorization_prime_le_iff_dvd hM hD.ne']
  intro p hp
  by_cases hd : p∣M
  · have hs := hsupport p hp hd
    have horder := root_order_factorization hM hz hr hma hO hp hs
    have hle := ((Nat.factorization_le_iff_dvd hO hpow).mpr hro) p
    have hlt := lte_factorization hq1 hD hp hs (fun he => h4 (he ▸ hd))
    omega
  · have he : M.factorization p=0 := by
      by_contra hn
      exact hd (Nat.dvd_of_factorization_pos hn)
    simp [he]

theorem binomial_irreducible {K : Type*} [Field K] [Fintype K]
    (M : Nat) (hM : 0<M)
    (hsupport : ∀ p, p.Prime → p∣M → p∣Fintype.card K-1)
    (h4 : 2∣M → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0) :
    Irreducible (X^M-C a : K[X]) := by
  let f : K[X] := X^M-C a
  have hdeg : f.natDegree=M := natDegree_X_pow_sub_C
  have hp : 0<f.natDegree := hdeg ▸ hM
  have hf0 : f≠0 := by intro hz; simp [hz] at hp
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hp
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis (f:=g) hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot g)=Fintype.card K^g.natDegree := by
    rw [Module.card_fintype pb.basis,Fintype.card_fin]
    rfl
  have hz : AdjoinRoot.mk g f=0 := (AdjoinRoot.mk_eq_zero).mpr hgf
  have hr : (AdjoinRoot.root g)^M=algebraMap K (AdjoinRoot g) a := by
    change AdjoinRoot.mk g (X^M-C a)=0 at hz
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at hz
    exact sub_eq_zero.mp hz
  have hd := root_degree_dvd (E:=AdjoinRoot g) (K:=K) _ M g.natDegree rfl
    hg.natDegree_pos hcard hM.ne' hsupport h4 a ha ha0 _ hr
  have hle : f.natDegree≤g.natDegree := hdeg ▸ Nat.le_of_dvd hg.natDegree_pos hd
  exact (associated_of_dvd_of_natDegree_le hgf hf0 hle).irreducible_iff.mp hg

theorem power_chain_irreducible {K : Type*} [Field K] [Fintype K]
    (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0) :
    Irreducible (X^(d^N)-C a : K[X]) := by
  refine binomial_irreducible _ (pow_pos hd _) (fun p hp h => hsupport p hp (hp.dvd_of_dvd_pow h))
    (fun h => h4 (Nat.prime_two.dvd_of_dvd_pow h)) a ha ha0

#print axioms emult_factor
#print axioms lte_factorization
#print axioms root_order_factorization
#print axioms root_degree_dvd
#print axioms binomial_irreducible
#print axioms power_chain_irreducible
end
end ATG.PaperIVGeneralDegree1087
