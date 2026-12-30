import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
namespace ATG.Top3211
open BigOperators

-- Faithful local components each have nonzero top. If total top
-- dimension is the semisimple algebra dimension, each multiplicity=1.
theorem multiplicity_one {I:Type*} [Fintype I]
    (d r:I→Nat) (hd:∀i,0<d i)(hr:∀i,1≤r i)
    (h:(∑ i,d i*r i)=∑ i,d i): ∀ i,r i=1 := by
  classical
  intro i
  by_contra he
  have hlt:1<r i:=lt_of_le_of_ne (hr i) (Ne.symm he)
  have hs:(∑ j:I,d j)<∑ j:I,d j*r j := by
    apply Finset.sum_lt_sum
    · intro j hj
      simpa using Nat.mul_le_mul_left (d j) (hr j)
    · refine ⟨i,Finset.mem_univ i,?_⟩
      simpa using Nat.mul_lt_mul_of_pos_left hlt (hd i)
  exact (not_lt_of_ge (le_of_eq h)) hs

section
variable {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
open scoped Pointwise

/-- Nilpotent ideal Nakayama without finiteness assumptions: if JN=N,
then all powers act as identity on N and its vanishing power kills N. -/
theorem nilpotent_fixed_zero (J:Ideal R) (N:Submodule R M) (k:Nat)
    (hJ:J^k=⊥)(h:J • N=N):N=⊥ := by
  have hp:∀m:Nat,(J^m) • N=N := by
    intro m;induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,Submodule.mul_smul,h,ih]
  have hz:=hp k
  rw [hJ] at hz
  simpa using hz.symm

/-- Exact lifting through a nilpotent radical: W+JV=V implies W=V.
No need to assume a cyclic generator for the original module. -/
theorem nilpotent_lift (J:Ideal R) (W:Submodule R M) (k:Nat)
    (hJ:J^k=⊥) (h:W ⊔ J • (⊤:Submodule R M)=⊤) : W=⊤ := by
  have hp:∀m:Nat,W ⊔ (J^m) • (⊤:Submodule R M)=⊤ := by
    intro m;induction m with
    | zero => simp
    | succ m ih =>
      calc W ⊔ (J^(m+1)) • (⊤:Submodule R M) = W ⊔ (J^m) • (J • (⊤:Submodule R M)) := by
             rw [pow_succ,Submodule.mul_smul]
           _ = W ⊔ ((J^m) • W ⊔ (J^m) • (J • (⊤:Submodule R M))) := by
             rw [←sup_assoc,sup_eq_left.mpr (Submodule.smul_le_right)]
           _ = W ⊔ (J^m) • (W ⊔ J • (⊤:Submodule R M)) := by rw [Submodule.smul_sup]
           _ = ⊤ := by rw [h,ih]
  have hh:=hp k
  rw [hJ] at hh
  simpa using hh

/-- In a multiplicity-free semisimple module, disjoint supports are
separated by an algebra idempotent; this local calculation ensures no
old generated part is lost when adding a complement vector. -/
theorem complement_add (e:R) (v w:M)
    (hv:e • v=v)(hw:e • w=0): e • (v+w)=v ∧ (1-e) • (v+w)=w := by
  have hh:e • (v+w)=v:=by simp [smul_add,hv,hw]
  exact ⟨hh,by rw [sub_smul,one_smul,hh];abel⟩
end
#print axioms multiplicity_one
#print axioms nilpotent_fixed_zero
#print axioms nilpotent_lift
#print axioms complement_add
end ATG.Top3211
