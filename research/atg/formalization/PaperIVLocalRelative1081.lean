import PaperIVLocalTower1081

/-! Each compact descriptor's two-degree instruction is literally the
adjunction of a root of its stated irreducible quadratic over the
preceding genuine field. -/
namespace ATG.PaperIVLocal1081
open Polynomial
open scoped Polynomial
noncomputable section

def relativePolynomial (j : Nat) : (StageField j)[X] := X^2-C (stageRoot j)
abbrev RelativeField (j : Nat) := AdjoinRoot (relativePolynomial j)

instance relativeFact (j : Nat) : Fact (Irreducible (relativePolynomial j)) :=
  ⟨stage_quadratic_irreducible j⟩
instance relativeField (j : Nat) : Field (RelativeField j) := AdjoinRoot.instField

def relativeBasis (j : Nat) := AdjoinRoot.powerBasis (relativeFact j).out.ne_zero

instance relativeFintype (j : Nat) : Fintype (RelativeField j) :=
  Fintype.ofEquiv _ (relativeBasis j).basis.equivFun.toEquiv.symm

theorem relative_card (j : Nat) : Fintype.card (RelativeField j)=Fintype.card (StageField (j+1)) := by
  rw [Module.card_fintype (relativeBasis j).basis,Fintype.card_fin,stage_card,stage_card]
  change (5^(2^j))^(relativePolynomial j).natDegree=5^(2^(j+1))
  rw [relativePolynomial,natDegree_X_pow_sub_C,←pow_mul,pow_succ]

def relativeMap (j : Nat) : RelativeField j →ₐ[StageField j] StageField (j+1) :=
  AdjoinRoot.liftAlgHom (relativePolynomial j) (Algebra.ofId (StageField j) (StageField (j+1)))
    (stageRoot (j+1)) (by
      simp only [relativePolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
      change (stageRoot (j+1))^2-stageEmbed j (stageRoot j)=0
      rw [stage_embed_root,sub_self])

theorem relativeMap_root (j : Nat) :
    relativeMap j (AdjoinRoot.root (relativePolynomial j))=stageRoot (j+1) := by
  unfold relativeMap
  rw [AdjoinRoot.liftAlgHom_root]

def relativeEquiv (j : Nat) : RelativeField j ≃ₐ[StageField j] StageField (j+1) :=
  AlgEquiv.ofBijective (relativeMap j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(relativeMap j).injective,relative_card j⟩)

theorem relativeEquiv_root (j : Nat) :
    relativeEquiv j (AdjoinRoot.root (relativePolynomial j))=stageRoot (j+1) :=
  relativeMap_root j

#print axioms relative_card
#print axioms relativeMap_root
#print axioms relativeEquiv_root
end
end ATG.PaperIVLocal1081
