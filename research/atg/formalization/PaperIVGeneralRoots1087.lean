import PaperIVGeneralDegree1087
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import PaperIVPowerChain1087

namespace ATG.PaperIVGeneralDegree1087
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

theorem power_chain_monic (d N : Nat) (hd : 0<d) (a : K) :
    (X^(d^N)-C a : K[X]).Monic := monic_X_pow_sub_C _ (by positivity)

theorem root_aeval {d N : Nat} {a : K} {r : E}
    (hr : r^(d^N)=algebraMap K E a) :
    aeval r (X^(d^N)-C a : K[X])=0 := by
  simp [map_sub, map_pow, hr]

/-- Every root has exactly the stated minimal polynomial, not merely
a degree lower bound in a chosen quotient. -/
theorem power_chain_minpoly (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (r : E) (hr : r^(d^N)=algebraMap K E a) :
    minpoly K r=(X^(d^N)-C a : K[X]) :=
  (minpoly.eq_of_irreducible_of_monic
    (power_chain_irreducible d N hd hsupport h4 a ha ha0)
    (root_aeval hr) (power_chain_monic d N hd a)).symm

theorem power_chain_root_integral {d N : Nat} (hd : 0<d) {a : K} {r : E}
    (hr : r^(d^N)=algebraMap K E a) : IsIntegral K r :=
  ⟨_,power_chain_monic d N hd a,root_aeval hr⟩

/-- Exact extension degree of the minimal polynomial of each root. -/
theorem power_chain_minpoly_degree (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (r : E) (hr : r^(d^N)=algebraMap K E a) :
    (minpoly K r).natDegree=d^N := by
  rw [power_chain_minpoly d N hd hsupport h4 a ha ha0 r hr,natDegree_X_pow_sub_C]

/-- Every actual root induces an embedding of its literal irreducible
quotient into the given field; root and all scalar coefficients preserved. -/
theorem power_chain_root_embedding (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (r : E) (hr : r^(d^N)=algebraMap K E a) :
    let f : K[X] := X^(d^N)-C a
    ∃ hi : Irreducible f,
      letI : Fact (Irreducible f) := ⟨hi⟩
      ∃ φ : AdjoinRoot f →ₐ[K] E,
        Function.Injective φ ∧ φ (AdjoinRoot.root f)=r ∧
        ∃ i : Fintype (AdjoinRoot f), @Fintype.card (AdjoinRoot f) i=Fintype.card K^(d^N) := by
  let f : K[X] := X^(d^N)-C a
  have hi : Irreducible f := power_chain_irreducible d N hd hsupport h4 a ha ha0
  letI : Fact (Irreducible f) := ⟨hi⟩
  let φ : AdjoinRoot f →ₐ[K] E := AdjoinRoot.liftAlgHom f (Algebra.ofId K E) r (root_aeval hr)
  let pb := AdjoinRoot.powerBasis (f:=f) hi.ne_zero
  letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot f)=Fintype.card K^(d^N) := by
    rw [Module.card_fintype pb.basis,Fintype.card_fin]
    change Fintype.card K^f.natDegree=Fintype.card K^(d^N)
    rw [show f.natDegree=d^N from natDegree_X_pow_sub_C]
  refine ⟨hi,φ,φ.injective,?_,inferInstance,hcard⟩
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Actual distinct roots in a splitting field or algebraic closure,
counted by Mathlib's set (not a multiset with repeated roots). -/
theorem power_chain_distinct_roots (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (hsplit : ((X^(d^N)-C a : K[X]).map (algebraMap K E)).Splits) :
    Fintype.card ((X^(d^N)-C a : K[X]).rootSet E)=d^N := by
  have hi := power_chain_irreducible d N hd hsupport h4 a ha ha0
  have hs : (X^(d^N)-C a : K[X]).Separable := PerfectField.separable_of_irreducible hi
  rw [card_rootSet_eq_natDegree hs hsplit,natDegree_X_pow_sub_C]

theorem power_chain_root_mem (d N : Nat) (hd : 0<d) (a : K) (r : E) :
    r∈(X^(d^N)-C a : K[X]).rootSet E ↔ r^(d^N)=algebraMap K E a := by
  rw [(power_chain_monic d N hd a).mem_rootSet]
  simp [map_sub,map_pow,sub_eq_zero]

/-- This exact equivalence can be composed with the normalized chart
bijection. It turns the ordinary equation-root subtype into the actual
distinct-root set. -/
def power_chain_root_equiv (d N : Nat) (hd : 0<d) (a : K) :
    {r : E // r^(d^N)=algebraMap K E a} ≃ ((X^(d^N)-C a : K[X]).rootSet E) where
  toFun r := ⟨r.val,(power_chain_root_mem d N hd a r.val).mpr r.property⟩
  invFun r := ⟨r.val,(power_chain_root_mem d N hd a r.val).mp r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem power_chain_equation_card (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (hsplit : ((X^(d^N)-C a : K[X]).map (algebraMap K E)).Splits) :
    Nat.card {r : E // r^(d^N)=algebraMap K E a}=d^N := by
  rw [Nat.card_congr (power_chain_root_equiv (E:=E) d N hd a),
    Nat.card_eq_fintype_card,power_chain_distinct_roots d N hd hsupport h4 a ha ha0 hsplit]

/-- Distinct normalized projective points, not merely roots. Every
splitting extension contains exactly d^(n+1) such points. -/
theorem power_chain_point_card (n d : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (hsplit : ((X^(d^(n+1))-C a : K[X]).map (algebraMap K E)).Splits) :
    Nat.card (ATG.PaperIVPowerChain1087.Point n d (algebraMap K E a))=d^(n+1) := by
  rw [← Nat.card_congr (ATG.PaperIVPowerChain1087.rootPointEquiv n d (algebraMap K E a))]
  exact power_chain_equation_card d (n+1) hd hsupport h4 a ha ha0 hsplit

/-- The genuine irreducible quotient is already a splitting field in
the sense that the full mapped polynomial splits there. This constructs
a concrete extension with all the distinct roots, no abstract closure
existence hypothesis required. -/
theorem power_chain_quotient_splits (d N : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0) :
    let f : K[X] := X^(d^N)-C a
    ∃ hi : Irreducible f,
      letI : Fact (Irreducible f) := ⟨hi⟩
      (f.map (algebraMap K (AdjoinRoot f))).Splits ∧
      ∃ i : Fintype (AdjoinRoot f), @Fintype.card (AdjoinRoot f) i=Fintype.card K^(d^N) := by
  let f : K[X] := X^(d^N)-C a
  have hi : Irreducible f := power_chain_irreducible d N hd hsupport h4 a ha ha0
  letI : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis (f:=f) hi.ne_zero
  letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  let Q := Fintype.card (AdjoinRoot f)
  have hQ : 1<Q := Fintype.one_lt_card
  have hcard : Q=Fintype.card K^(d^N) := by
    unfold Q
    rw [Module.card_fintype pb.basis,Fintype.card_fin]
    change Fintype.card K^f.natDegree=Fintype.card K^(d^N)
    rw [show f.natDegree=d^N from natDegree_X_pow_sub_C]
  have hz : AdjoinRoot.mk f (X^Q-X)=0 := by
    rw [map_sub,map_pow,AdjoinRoot.mk_X,FiniteField.pow_card,sub_self]
  have hdiv : f∣(X^Q-X) := (AdjoinRoot.mk_eq_zero).mp hz
  have hdiv' := map_dvd (Polynomial.mapRingHom (algebraMap K (AdjoinRoot f))) hdiv
  change f.map (algebraMap K (AdjoinRoot f)) ∣ (X^Q-X : K[X]).map (algebraMap K (AdjoinRoot f)) at hdiv'
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at hdiv'
  have hsp : Splits (X^Q-X : (AdjoinRoot f)[X]) := by
    rw [splits_iff_card_roots,show Q=Fintype.card (AdjoinRoot f) from rfl,
      FiniteField.roots_X_pow_card_sub_X,Finset.card_val,Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ]
  exact ⟨hi,hsp.splits_of_dvd (FiniteField.X_pow_card_sub_X_ne_zero _ hQ) hdiv',inferInstance,hcard⟩

/-- The first normalized chart coordinate of every geometric point has
minimal degree d^(n+1). All remaining coordinates are its stated powers. -/
theorem power_chain_point_minpoly_degree (n d : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (y : ATG.PaperIVPowerChain1087.Point n d (algebraMap K E a)) :
    (minpoly K (y.val 0)).natDegree=d^(n+1) ∧
      ∀ i, y.val i=(y.val 0)^(d^i.val) := by
  refine ⟨power_chain_minpoly_degree d (n+1) hd hsupport h4 a ha ha0 _
    (ATG.PaperIVPowerChain1087.affine_root n d _ y.val y.property),?_⟩
  exact ATG.PaperIVPowerChain1087.affine_power n d _ y.val y.property

/-- One actual embedded irreducible quotient of the exact cardinality
carries every normalized coordinate of each geometric point. The first
coordinate forces this degree, rather than merely allowing this field. -/
theorem power_chain_point_field (n d : Nat) (hd : 0<d)
    (hsupport : ∀ p, p.Prime → p∣d → p∣Fintype.card K-1)
    (h4 : 2∣d → 4∣Fintype.card K-1)
    (a : K) (ha : orderOf a=Fintype.card K-1) (ha0 : a≠0)
    (y : ATG.PaperIVPowerChain1087.Point n d (algebraMap K E a)) :
    let f : K[X] := X^(d^(n+1))-C a
    ∃ hi : Irreducible f,
      letI : Fact (Irreducible f) := ⟨hi⟩
      ∃ φ : AdjoinRoot f →ₐ[K] E,
        Function.Injective φ ∧ φ (AdjoinRoot.root f)=y.val 0 ∧
        (∀ i : Fin (n+1), φ ((AdjoinRoot.root f)^(d^i.val))=y.val i) ∧
        ∃ j : Fintype (AdjoinRoot f), @Fintype.card (AdjoinRoot f) j=Fintype.card K^(d^(n+1)) := by
  have hh := power_chain_root_embedding d (n+1) hd hsupport h4 a ha ha0 (y.val 0)
    (ATG.PaperIVPowerChain1087.affine_root n d _ y.val y.property)
  dsimp only at hh ⊢
  obtain ⟨hi,φ,hφ,hroot,hcard⟩ := hh
  refine ⟨hi,φ,hφ,hroot,?_,hcard⟩
  intro i
  rw [map_pow,hroot]
  exact (ATG.PaperIVPowerChain1087.affine_power n d _ y.val y.property i).symm

#print axioms power_chain_monic
#print axioms root_aeval
#print axioms power_chain_minpoly
#print axioms power_chain_root_integral
#print axioms power_chain_minpoly_degree
#print axioms power_chain_root_embedding
#print axioms power_chain_distinct_roots
#print axioms power_chain_root_mem
#print axioms power_chain_root_equiv
#print axioms power_chain_equation_card
#print axioms power_chain_point_card
#print axioms power_chain_quotient_splits
#print axioms power_chain_point_minpoly_degree
#print axioms power_chain_point_field
end
end ATG.PaperIVGeneralDegree1087
