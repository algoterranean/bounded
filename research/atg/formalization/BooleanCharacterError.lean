import BooleanTensorSpan

/-! The exact finite-dimensional character approximation lower bound.
Actual polynomial P of degree d cannot agree with the full character
except on fewer than the complementary rank threshold of the cube. -/
namespace ATG.BooleanTensorLower
open scoped BigOperators
open MvPolynomial
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def LowIndex (I : Type*) [Fintype I] (s : Nat) := { S : Finset I // S.card≤s}
noncomputable instance lowIndexFintype (s : Nat) : Fintype (LowIndex I s) := by
  classical
  unfold LowIndex
  infer_instance

def inversePoly (w : K) (s : Nat) (c : LowIndex I s→K) : MvPolynomial I K :=
  ∑ S : LowIndex I s, C (c S)*charPoly w⁻¹ S.val

theorem inversePoly_degree (w : K) (s : Nat) (c : LowIndex I s→K) :
    (inversePoly w s c).totalDegree≤s := by
  classical
  unfold inversePoly
  apply (totalDegree_finset_sum _ _).trans
  apply Finset.sup_le
  intro S hS
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (charPoly_degree w⁻¹ S.val).trans S.property

theorem inversePoly_eval (w : K) (s : Nat) (c : LowIndex I s→K) :
    evalBool (inversePoly w s c) = fun x=>∑ S : LowIndex I s,c S*charProduct w⁻¹ S.val x := by
  classical
  funext x
  unfold inversePoly evalBool
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S hs
  rw [map_mul,eval_C]
  congr 1
  exact congrFun (charPoly_eval w⁻¹ S.val) x

theorem inversePoly_shift (w : K) (hw : w≠0) (s : Nat) (c : LowIndex I s→K) :
    charProduct w Finset.univ * evalBool (inversePoly w s c) =
      ∑ S : LowIndex I s, c S • charProduct w (Finset.univ \ S.val) := by
  classical
  funext x
  rw [Pi.mul_apply,inversePoly_eval]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hs
  rw [mul_left_comm,complement_shift w hw S.val x]

theorem inversePoly_shift_high (w : K) (hw : w≠0) (s : Nat) (c : LowIndex I s→K) :
    charProduct w Finset.univ * evalBool (inversePoly w s c) ∈
      highSpace w (Fintype.card I-s) := by
  classical
  rw [inversePoly_shift w hw]
  apply Submodule.sum_mem
  intro S hs
  apply Submodule.smul_mem
  apply char_mem
  change Fintype.card I-s ≤ (Finset.univ \ S.val).card
  rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  exact Nat.sub_le_sub_left S.property _

def errorSet (w : K) (P : MvPolynomial I K) : Finset (I→Bool) := by
  classical
  exact Finset.univ.filter fun x=>evalBool P x≠charProduct w Finset.univ x

theorem errorSet_mem (w : K) (P : MvPolynomial I K) (x : I→Bool) :
    x∈errorSet w P ↔ evalBool P x≠charProduct w Finset.univ x := by
  classical
  simp [errorSet]

/-- Finite Smolensky character bound. No circuit asymptotic, rank assumption,
or hypothesis about how a polynomial was constructed. -/
theorem character_error_card (w : K) (hw0 : w≠0) (hw1 : w≠1)
    (P : MvPolynomial I K) (d s : Nat) (hd : P.totalDegree≤d)
    (hgap : d+s+s<Fintype.card I) :
    Fintype.card (LowIndex I s)≤(errorSet w P).card := by
  classical
  by_contra hsmall
  have hdim : (errorSet w P).card<Fintype.card (LowIndex I s) := by omega
  have hwi : w⁻¹≠1 := by
    intro h
    apply hw1
    simpa using congrArg Inv.inv h
  let F (S : LowIndex I s) := charProduct w⁻¹ S.val
  have hF : LinearIndependent K F :=
    (tensor_linearIndependent (I:=I) w⁻¹ hwi).comp _ Subtype.val_injective
  obtain ⟨c,hc,hvan⟩ := vanishing_function F hF (errorSet w P) hdim
  let Q := inversePoly w s c
  have hdeg := inversePoly_degree w s c
  have hQ : evalBool Q≠0 := by
    change evalBool (inversePoly w s c)≠0
    rw [inversePoly_eval]
    exact hc
  have hsame : evalBool P*evalBool Q=charProduct w Finset.univ * evalBool Q := by
    funext x
    simp only [Pi.mul_apply]
    by_cases he : x∈errorSet w P
    · have hz : evalBool Q x=0 := by
        change evalBool (inversePoly w s c) x=0
        rw [inversePoly_eval]
        exact hvan x he
      rw [hz,mul_zero,mul_zero]
    · have hh : evalBool P x=charProduct w Finset.univ x := by
        by_contra hne
        exact he ((errorSet_mem w P x).mpr hne)
      rw [hh]
  have hlo : evalBool P*evalBool Q ∈ lowSpace w (d+s) := by
    rw [←evalBool_mul]
    apply evalBool_mem_low w hw1
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hdeg)
  have hhi : evalBool P*evalBool Q ∈ highSpace w (Fintype.card I-s) := by
    rw [hsame]
    exact inversePoly_shift_high w hw0 s c
  have hz := (Submodule.disjoint_def.mp (low_high_disjoint (I:=I) w hw1 (by omega))) _ hlo hhi
  rw [hsame] at hz
  apply hQ
  funext x
  have hprod : charProduct w Finset.univ x≠0 := by
    unfold charProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    cases hx : x i <;> simp [hx,hw0]
  have hx := congrFun hz x
  exact (mul_eq_zero.mp hx).resolve_left hprod

#print axioms inversePoly_degree
#print axioms inversePoly_eval
#print axioms inversePoly_shift
#print axioms inversePoly_shift_high
#print axioms errorSet_mem
#print axioms character_error_card
end
end ATG.BooleanTensorLower

namespace ATG.BooleanTensorLower
open scoped BigOperators
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def lowIndexEquiv (s : Nat) :
    LowIndex I s ≃ (Σ k : Fin (s+1), {S : Finset I // S.card=k.val}) where
  toFun S := ⟨⟨S.val.card,by have := S.property; omega⟩,⟨S.val,rfl⟩⟩
  invFun p := ⟨p.2.val,by have h:=p.1.isLt; rw [p.2.property]; omega⟩
  left_inv S := rfl
  right_inv p := by
    obtain ⟨k,S⟩ := p
    obtain ⟨j,hj⟩ := k
    obtain ⟨T,hT⟩ := S
    dsimp at hT
    subst j
    rfl

theorem lowIndex_card (s : Nat) :
    Fintype.card (LowIndex I s) = ∑ j∈Finset.range (s+1),(Fintype.card I).choose j := by
  classical
  rw [Fintype.card_congr (lowIndexEquiv (I:=I) s),Fintype.card_sigma]
  simp_rw [Fintype.card_finset_len]
  rw [Fin.sum_univ_eq_sum_range]

#print axioms lowIndex_card
end
end ATG.BooleanTensorLower
