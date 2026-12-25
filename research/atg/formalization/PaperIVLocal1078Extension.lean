import PaperIVLocal1078Matched
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A genuine common degree-two extension exists for every finite base field:
x²−x is not injective (0,1 collide) and hence misses a value. A rootless
quadratic has an irreducible factor of exact degree two. The actual quotient
field and actual simultaneous matched point are obtained. -/
namespace ATG.PaperIVLocal1078
open ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
open Polynomial Function
open scoped Polynomial
variable {F : Type*} [Field F] [Fintype F]

theorem exists_quadratic_irreducible :
    ∃ g : F[X], Irreducible g ∧ g.natDegree=2 := by
  classical
  let f : F→F := fun x => x^2-x
  have hni : ¬ Injective f := by
    intro h
    have hz : f 0=f 1 := by simp [f]
    exact zero_ne_one (h hz)
  have hns : ¬ Surjective f := fun h => hni (Finite.injective_iff_surjective.mpr h)
  unfold Surjective at hns
  push_neg at hns
  obtain ⟨c,hc⟩ := hns
  let p : F[X] := X^2-X-C c
  have hp : p.natDegree=2 := by unfold p; compute_degree!
  have hpno : ∀ x : F, ¬ IsRoot p x := by
    intro x hx
    exact hc x (by
      unfold IsRoot p at hx
      simp only [eval_sub,eval_pow,eval_X,eval_C] at hx
      exact sub_eq_zero.mp hx)
  obtain ⟨g,hg,hgp⟩ := exists_irreducible_of_natDegree_pos (show 0<p.natDegree by omega)
  have hd1 : 0<g.natDegree := hg.natDegree_pos
  have hd2 : g.natDegree≤2 := by
    have hpn : p≠0 := by intro h; simp [h] at hp
    exact (natDegree_le_of_dvd hgp hpn).trans hp.le
  refine ⟨g,hg,?_⟩
  by_contra hnd
  have hd : g.natDegree=1 := by omega
  have hg1 : g.degree=1 := by
    rw [degree_eq_natDegree hg.ne_zero, hd]; rfl
  obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one hg1
  obtain ⟨q,hq⟩ := hgp
  exact hpno x (by rw [hq,IsRoot.def,eval_mul,hx,zero_mul])

/-- No external extension supplied: the output identifies one actual
irreducible quadratic and a complete assignment over its quotient field. -/
theorem matched_in_quadratic_quotient {V I : Type*} [Fintype V] [DecidableEq V]
    (rows : I→LocalRow F V) (owner : I→V)
    (hinj : Injective owner) (hs : ∀ i, Supported (owner i) (rows i)) :
    ∃ g : F[X], ∃ hg : Irreducible g, g.natDegree=2 ∧
      (letI : Fact (Irreducible g) := ⟨hg⟩
       ∃ a : V→Line (AdjoinRoot g), ∀ i, RowHolds a (rows i)) := by
  obtain ⟨g,hg,hd⟩ := exists_quadratic_irreducible (F:=F)
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot g)=Fintype.card F^2 := by
    rw [Module.card_fintype pb.basis,Fintype.card_fin]
    change Fintype.card F^g.natDegree=_
    rw [hd]
  exact ⟨g,hg,hd,all_matched_rows hcard rows owner hinj hs⟩

#print axioms exists_quadratic_irreducible
#print axioms matched_in_quadratic_quotient
end ATG.PaperIVLocal1078
