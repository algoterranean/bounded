import BooleanTensorLower
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-! Boolean tensor product basis: exact two-coordinate elimination over an
arbitrary field and actual character support, no assumed independence. -/
namespace ATG.BooleanTensorLower
open scoped BigOperators
noncomputable section
variable {K I : Type*} [Field K] [DecidableEq I]

theorem char_update_away (w : K) (a : I) (S : Finset I) (ha : a∉S)
    (x : I→Bool) (b : Bool) :
    charProduct w S (Function.update x a b)=charProduct w S x := by
  unfold charProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (by intro he; subst i; contradiction)]

theorem char_insert_update (w : K) (a : I) (S : Finset I) (ha : a∉S)
    (x : I→Bool) (b : Bool) :
    charProduct w (insert a S) (Function.update x a b) =
      (if b then w else 1)*charProduct w S x := by
  unfold charProduct
  rw [Finset.prod_insert ha,Function.update_self]
  change _ * charProduct w S (Function.update x a b) = _
  rw [char_update_away w a S ha]
  rfl

/-- Exact independence of all character products indexed by subsets of a
finite coordinate set. Two evaluations at the fresh coordinate separate
the two halves, because w-1 is invertible. -/
theorem tensor_coefficients_zero (w : K) (hw : w≠1) (T : Finset I)
    (c : Finset I→K)
    (h : ∀ x : I→Bool, ∑ S∈T.powerset,c S*charProduct w S x=0) :
    ∀ S⊆T,c S=0 := by
  classical
  induction T using Finset.induction_on generalizing c with
  | empty =>
    intro S hS
    have hzero : S=∅ := Finset.subset_empty.mp hS
    subst S
    simpa [charProduct] using h (fun _=>false)
  | insert a T ha ih =>
    let L (x : I→Bool) := ∑ S∈T.powerset,c S*charProduct w S x
    let R (x : I→Bool) := ∑ S∈T.powerset,c (insert a S)*charProduct w S x
    have hpair (x : I→Bool) (b : Bool) : L x+(if b then w else 1)*R x=0 := by
      have hh := h (Function.update x a b)
      rw [Finset.sum_powerset_insert ha] at hh
      have hleft : (∑ S∈T.powerset,c S*charProduct w S (Function.update x a b))=L x := by
        unfold L
        apply Finset.sum_congr rfl
        intro S hS
        have hs : a∉S := fun hs=>ha ((Finset.mem_powerset.mp hS) hs)
        rw [char_update_away w a S hs]
      have hright : (∑ S∈T.powerset,c (insert a S)*charProduct w (insert a S) (Function.update x a b)) =
          (if b then w else 1)*R x := by
        unfold R
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hs : a∉S := fun hs=>ha ((Finset.mem_powerset.mp hS) hs)
        rw [char_insert_update w a S hs]
        ring
      rwa [hleft,hright] at hh
    have hR (x : I→Bool) : R x=0 := by
      have h0 : L x+R x=0 := by simpa using hpair x false
      have h1 : L x+w*R x=0 := by simpa using hpair x true
      have hz : (w-1)*R x=0 := by
        calc
          (w-1)*R x = (L x+w*R x)-(L x+R x) := by ring
          _ = 0 := by rw [h1,h0,sub_zero]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw)
    have hL (x : I→Bool) : L x=0 := by
      have h0 : L x+R x=0 := by simpa using hpair x false
      simpa [hR x] using h0
    intro S hS
    by_cases hs : a∈S
    · have hh : S.erase a ⊆ T := by
        intro i hi
        have hei := Finset.mem_erase.mp hi
        rcases Finset.mem_insert.mp (hS hei.2) with rfl | ht
        · exact False.elim (hei.1 rfl)
        · exact ht
      have he := ih (fun S=>c (insert a S)) hR (S.erase a) hh
      change c (insert a (S.erase a)) = 0 at he
      rwa [Finset.insert_erase hs] at he
    · have hh : S⊆T := by
        intro i hi
        rcases Finset.mem_insert.mp (hS hi) with rfl|ht
        · contradiction
        · exact ht
      exact ih c hL S hh

theorem tensor_linearIndependent [Fintype I] (w : K) (hw : w≠1) :
    LinearIndependent K (fun S : Finset I => charProduct w S) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h
  have hu : (Finset.univ : Finset (Finset I)) = (Finset.univ : Finset I).powerset :=
    by ext S; simp
  have hh (x : I→Bool) : ∑ S∈(Finset.univ : Finset I).powerset,c S*charProduct w S x=0 := by
    rw [←hu]
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h x
  intro S
  exact tensor_coefficients_zero w hw Finset.univ c hh S (Finset.subset_univ _)

#print axioms char_update_away
#print axioms char_insert_update
#print axioms tensor_coefficients_zero
#print axioms tensor_linearIndependent
end
end ATG.BooleanTensorLower
