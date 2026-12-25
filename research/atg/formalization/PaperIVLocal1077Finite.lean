import PaperIVLocal1077
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Factors

/-! Every literal quadratic over a finite field has a root in any fixed
degree-two extension, including characteristic two. We use the quotient
by an irreducible factor and the actual finite cardinal exponent identity.
This is ordinary field algebra, not a proof of bounded arithmetic totality. -/
namespace ATG.PaperIVLocal1077
open Polynomial
open scoped Polynomial
variable {F E : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]

theorem lowDegree_root (hc : Fintype.card E = Fintype.card F^2)
    (p : F[X]) (hp : 0<p.natDegree) (hdeg : p.natDegree≤2) :
    ∃ x : E, (p.map (algebraMap F E)).eval x=0 := by
  obtain ⟨g,hg,hgp⟩ := exists_irreducible_of_natDegree_pos hp
  have hgn : g.natDegree≤2 :=
    (natDegree_le_of_dvd hgp (by intro h; simp [h] at hp)).trans hdeg
  have hgp0 : 0<g.natDegree := hg.natDegree_pos
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Module.card_fintype pb.basis,Fintype.card_fin]
    rfl
  let r := AdjoinRoot.root g
  have hr : r ^ (Fintype.card F ^ g.natDegree) = r := by
    rw [← hcard]
    exact FiniteField.pow_card r
  have hr2 : r ^ (Fintype.card F ^ 2) = r := by
    have hcases : g.natDegree=1 ∨ g.natDegree=2 := by omega
    rcases hcases with h1|h2
    · rw [h1,pow_one] at hr
      rw [pow_two,pow_mul,hr,hr]
    · simpa [h2] using hr
  have hdvd : g ∣ (X ^ Fintype.card F ^ 2 - X : F[X]) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_pow,AdjoinRoot.mk_X]
    exact sub_eq_zero.mpr hr2
  have hsplit : Splits (X ^ Fintype.card E - X : E[X]) := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card]
    simp
  have hdvd' : g.map (algebraMap F E) ∣ (X ^ Fintype.card E - X : E[X]) := by
    have h := (map_dvd_map' (algebraMap F E)).mpr hdvd
    simpa [hc,map_sub,map_pow,map_X] using h
  have hgs := hsplit.splits_of_dvd (FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card) hdvd'
  obtain ⟨x,hx⟩ := hgs.exists_eval_eq_zero (by rw [degree_map]; exact degree_ne_of_natDegree_ne (Nat.ne_of_gt hgp0))
  obtain ⟨k,hk⟩ := hgp
  refine ⟨x,?_⟩
  rw [hk,Polynomial.map_mul,eval_mul,hx,zero_mul]

theorem quadratic_root (hc : Fintype.card E = Fintype.card F^2)
    (a b c : F) (ha : a≠0) :
    ∃ x : E, algebraMap F E a*x^2+algebraMap F E b*x+algebraMap F E c=0 := by
  let p : F[X] := C a*X^2+C b*X+C c
  have hp : p.natDegree=2 := by
    unfold p
    compute_degree!
  obtain ⟨x,hx⟩ := lowDegree_root hc p (by omega) (by omega)
  exact ⟨x,by simpa [p] using hx⟩

#print axioms lowDegree_root
#print axioms quadratic_root
end ATG.PaperIVLocal1077
