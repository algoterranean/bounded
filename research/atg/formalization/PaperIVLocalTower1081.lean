import FivePowerPath

/-! Genuine named quadratic tower for the same F5 binomial family. Each
stage is an actual irreducible quotient field. The preceding generator
maps to the square of the next, and the actual relative dimension is
exactly two. No claim about arbitrary tower arithmetic complexity. -/
namespace ATG.PaperIVLocal1081
open ATG.FivePowerQuotient ATG.FivePowerDegree Polynomial
open scoped Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def stagePolynomial (j : Nat) : F5[X] := X^(2^j)-C 2
abbrev StageField (j : Nat) := AdjoinRoot (stagePolynomial j)

instance stageFact (j : Nat) : Fact (Irreducible (stagePolynomial j)) :=
  ⟨two_binomial_irreducible j⟩
instance stageField (j : Nat) : Field (StageField j) := AdjoinRoot.instField
instance stageChar (j : Nat) : CharP (StageField j) 5 :=
  charP_of_injective_algebraMap (algebraMap F5 (StageField j)).injective 5

theorem stage_nonzero (j : Nat) : stagePolynomial j ≠ 0 := (stageFact j).out.ne_zero

def stageBasis (j : Nat) := AdjoinRoot.powerBasis (stage_nonzero j)
instance stageFintype (j : Nat) : Fintype (StageField j) :=
  Fintype.ofEquiv _ (stageBasis j).basis.equivFun.toEquiv.symm

theorem stage_card (j : Nat) : Fintype.card (StageField j)=5^(2^j) := by
  rw [Module.card_fintype (stageBasis j).basis,ZMod.card,Fintype.card_fin]
  change 5^(stagePolynomial j).natDegree=5^(2^j)
  rw [stagePolynomial,natDegree_X_pow_sub_C]

def stageRoot (j : Nat) : StageField j := AdjoinRoot.root (stagePolynomial j)
theorem stage_root (j : Nat) : (stageRoot j)^(2^j)=2 := by
  have hz : AdjoinRoot.mk (stagePolynomial j) (stagePolynomial j)=0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  change AdjoinRoot.mk (stagePolynomial j) (X^(2^j)-C (2:F5))=0 at hz
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_ofNat] at hz
  exact sub_eq_zero.mp hz

theorem stage_zero_root : stageRoot 0=2 := by simpa using stage_root 0

theorem next_root_power (j : Nat) : ((stageRoot (j+1))^2)^(2^j)=2 := by
  rw [←pow_mul,mul_comm (2:Nat),←pow_succ]
  exact stage_root (j+1)

/-- Literal embedded previous field, sending its generator to the square
of the next generator. -/
def stageEmbed (j : Nat) : StageField j →ₐ[F5] StageField (j+1) :=
  AdjoinRoot.liftAlgHom (stagePolynomial j) (Algebra.ofId F5 (StageField (j+1)))
    ((stageRoot (j+1))^2) (by
      simp [stagePolynomial,next_root_power]
      rw [map_ofNat,sub_self])

theorem stage_embed_root (j : Nat) :
    stageEmbed j (stageRoot j)=(stageRoot (j+1))^2 := by
  unfold stageEmbed stageRoot
  rw [AdjoinRoot.liftAlgHom_root]

theorem stage_embed_injective (j : Nat) : Function.Injective (stageEmbed j) :=
  (stageEmbed j).injective

instance stageAlgebra (j : Nat) : Algebra (StageField j) (StageField (j+1)) :=
  (stageEmbed j).toRingHom.toAlgebra

theorem stage_relative_degree (j : Nat) :
    Module.finrank (StageField j) (StageField (j+1))=2 := by
  have hc := Module.card_eq_pow_finrank (K:=StageField j) (V:=StageField (j+1))
  rw [stage_card,stage_card,←pow_mul] at hc
  have he := Nat.pow_right_injective (by decide : 2≤5) hc
  rw [pow_succ] at he
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) he.symm

theorem no_base_square_root (j : Nat) : ¬∃ r : StageField j, r^2=stageRoot j := by
  rintro ⟨r,hr⟩
  have hp : r^(2^(j+1))=2 := by
    rw [pow_succ,mul_comm (2^j) 2,pow_mul,hr,stage_root]
  have hd := two_root_degree_dvd (j+1) (2^j) (stage_card j) hp
  have hl := Nat.le_of_dvd (by positivity : 0<2^j) hd
  rw [pow_succ] at hl
  have hz : 0<(2:Nat)^j := by positivity
  omega

theorem stage_quadratic_irreducible (j : Nat) :
    Irreducible (X^2-C (stageRoot j) : (StageField j)[X]) := by
  let p : (StageField j)[X] := X^2-C (stageRoot j)
  have hp : p.natDegree=2 := natDegree_X_pow_sub_C
  have hp0 : p≠0 := by intro h; simp [h] at hp
  change Irreducible p
  refine ⟨not_isUnit_of_natDegree_pos p (by omega),?_⟩
  intro u v he
  by_contra h
  push_neg at h
  have hu0 : u≠0 := by intro h; exact hp0 (by rw [he,h,zero_mul])
  have hv0 : v≠0 := by intro h; exact hp0 (by rw [he,h,mul_zero])
  have degree_pos (q : (StageField j)[X]) (hq0 : q≠0) (hqu : ¬IsUnit q) : 0<q.natDegree := by
    by_contra h
    have hd : q.natDegree=0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hd
    apply hqu
    apply Polynomial.isUnit_iff.mpr
    refine ⟨q.coeff 0,isUnit_iff_ne_zero.mpr ?_,hC.symm⟩
    intro h0
    exact hq0 (by rw [hC,h0,C_0])
  have hdu := degree_pos u hu0 h.1
  have hdv := degree_pos v hv0 h.2
  have hsum : u.natDegree+v.natDegree=2 := by
    rw [←natDegree_mul hu0 hv0,←he,hp]
  have hdeg : u.degree=1 := by
    rw [degree_eq_natDegree hu0,show u.natDegree=1 by omega]
    rfl
  obtain ⟨r,hr⟩ := exists_root_of_degree_eq_one hdeg
  change u.eval r=0 at hr
  have hpr : IsRoot p r := by rw [he,IsRoot.def,eval_mul,hr,zero_mul]
  apply no_base_square_root j
  refine ⟨r,?_⟩
  unfold p IsRoot at hpr
  simpa using sub_eq_zero.mp (show r^2-stageRoot j=0 by simpa using hpr)

#print axioms stage_nonzero
#print axioms stage_card
#print axioms stage_root
#print axioms stage_zero_root
#print axioms next_root_power
#print axioms stage_embed_root
#print axioms stage_embed_injective
#print axioms stage_relative_degree
#print axioms no_base_square_root
#print axioms stage_quadratic_irreducible
end
end ATG.PaperIVLocal1081
