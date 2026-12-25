import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The tensor-character route to the Smolensky target lower bound.
This module proves the actual finite-dimensional vanishing-vector and
complement-shift kernels. Full low-degree polynomial span and Boolean
tensor-basis independence are separate follow-on tasks. -/
namespace ATG.BooleanTensorLower
open scoped BigOperators
open Module
noncomputable section
variable {K X J I : Type*} [Field K] [Fintype J]

def restrictSum (F : J→X→K) (E : Finset X) : (J→K) →ₗ[K] ({x // x∈E}→K) where
  toFun c x := ∑ j, c j * F j x
  map_add' a b := by
    funext x
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum,mul_assoc]

/-- Fewer scalar equations than coefficient dimensions leave a genuinely
nonzero coefficient vector in the exact linear kernel. -/
theorem vanishing_coefficients (F : J→X→K) (E : Finset X)
    (h : E.card < Fintype.card J) :
    ∃ c : J→K, c≠0 ∧ ∀ x∈E, ∑ j, c j*F j x=0 := by
  classical
  let L := restrictSum F E
  have hn : ¬ Function.Injective L := by
    intro hi
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr
    omega
  have hh : ∃ a b : J→K, L a=L b ∧ a≠b := by
    by_contra hh
    apply hn
    intro a b he
    by_contra hne
    exact hh ⟨a,b,he,hne⟩
  obtain ⟨a,b,he,hne⟩ := hh
  refine ⟨a-b,sub_ne_zero.mpr hne,fun x hx=>?_⟩
  have hc : L (a-b)=0 := by rw [map_sub,he,sub_self]
  exact congrFun hc ⟨x,hx⟩

/-- If the coefficient family is genuinely independent, the vanishing
coefficient vector gives a nonzero actual Boolean-cube function. -/
theorem vanishing_function (F : J→X→K) (hF : LinearIndependent K F)
    (E : Finset X) (h : E.card<Fintype.card J) :
    ∃ c : J→K, (fun x=>∑ j,c j*F j x)≠0 ∧ ∀ x∈E,∑ j,c j*F j x=0 := by
  classical
  obtain ⟨c,hc,he⟩ := vanishing_coefficients F E h
  refine ⟨c,fun hz=>hc ?_,he⟩
  have hsum : ∑ j,c j • F j=0 := by
    funext x
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hz x
  have hzero := (linearIndependent_iff' (R:=K)).mp hF Finset.univ c hsum
  funext j
  exact hzero j (Finset.mem_univ j)

/-- Multiplying the inverse character indexed by S by the full character
shifts exactly to the complementary product. This is an actual identity
in the tensor product of the coordinate function spaces. -/
def charProduct (w : K) (S : Finset I) (x : I→Bool) : K :=
  ∏ i∈S, if x i then w else 1

theorem complement_shift [DecidableEq I] [Fintype I] (w : K) (hw : w≠0)
    (S : Finset I) (x : I→Bool) :
    charProduct w Finset.univ x * charProduct w⁻¹ S x =
      charProduct w (Finset.univ \ S) x := by
  have hneq : charProduct w S x ≠ 0 := by
    unfold charProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    cases h : x i <;> simp [h,hw]
  have hinv : charProduct w⁻¹ S x = (charProduct w S x)⁻¹ := by
    unfold charProduct
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    cases h : x i <;> simp [h]
  have hsplit : charProduct w (Finset.univ \ S) x * charProduct w S x =
      charProduct w Finset.univ x := by
    unfold charProduct
    exact Finset.prod_sdiff (Finset.subset_univ S)
  rw [←hsplit,hinv,mul_assoc,mul_inv_cancel₀ hneq,mul_one]

#print axioms vanishing_coefficients
#print axioms vanishing_function
#print axioms complement_shift
end
end ATG.BooleanTensorLower
