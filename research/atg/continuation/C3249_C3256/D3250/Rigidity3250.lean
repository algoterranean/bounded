import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.BigOperators
namespace ATG.Rigidity3250
open scoped BigOperators
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J]

/-- The coordinate functional of a retained CP matrix factor vanishes on
all other CP factors and hence on every added basis factor. Applied to the
actual constant slice expansion it pins the coefficient of the old derivative. -/
theorem pinned_coefficient (A : I → V) (B : J → V) (C : V)
    (s : I → K) (t : J → K) (i : I) (ell : V →ₗ[K] K)
    (h : C = (∑ j,s j • A j) + ∑ j,t j • B j)
    (hi : ell (A i)=1) (ho : ∀ j, j≠i → ell (A j)=0)
    (hb : ∀ j,ell (B j)=0) (old : K) (hc : ell C=old) :
    s i=old := by
  have hp : ell C = s i := by
    rw [h,map_add,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    have hB : (∑ x,t x*ell (B x))=0 := by simp [hb]
    rw [hB,add_zero,Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hn; simp [ho b hn]
    · simp
  exact hp.symm.trans hc

/-- A pure old vector is fixed by pivot correction. -/
theorem pure_projection (old : V) (f : V →ₗ[K] V) :
    old-f 0=old := by simp

theorem changed_not_retained {α : Type*} (s old : α→Bool)
    (keep : α→Prop) (h:∀i,keep i→s i=old i) :
    ∀i,s i≠old i→¬keep i := fun i hd hk=>hd (h i hk)
theorem edit_card_lower {α : Type*} [DecidableEq α]
    (changed missing : Finset α) (h : ∀ i∈changed, i∈missing) :
    changed.card≤missing.card := Finset.card_le_card h

#print axioms edit_card_lower
#print axioms pinned_coefficient
#print axioms pure_projection
#print axioms changed_not_retained
end ATG.Rigidity3250
