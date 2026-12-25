import GuardedCantorFiberNecessity
import PaperIIICantorCompactKernel

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Set
noncomputable section

/-- The independent constructive kernel uses the same concrete frontier
family, rational box coding, and actual partial-recursive semidecision
notions. These are definitional equalities, not transfer assumptions. -/
theorem cantorFiber_kernel_eq (S : Set Nat) :
    cantorFiber S = ATGPaperIIICantorCompactKernel.cantorFiber S := rfl

theorem CEAbsent_kernel_iff (S : Set Nat) :
    CEAbsent S ↔ ATGPaperIIICantorCompactKernel.CEAbsent S := Iff.rfl

theorem CEBoxAvoid_kernel_iff (A : Set ResourcePoint) :
    CEBoxAvoid A ↔ ATGPaperIIICantorCompactKernel.CEBoxAvoid A := Iff.rfl

theorem CEAbsent_implies_cantorFiber_boxes (S : Set Nat) (h : CEAbsent S) :
    CEBoxAvoid (cantorFiber S) := by
  rw [cantorFiber_kernel_eq S,CEBoxAvoid_kernel_iff]
  exact ATGPaperIIICantorCompactKernel.CEAbsent_implies_cantorFiber_boxes S
    ((CEAbsent_kernel_iff S).mp h)

theorem cantorFiber_enumerable_iff_CEAbsent (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (S : Set Nat) : GodelEnumerable (cantorFiberTheory p q S) ↔ CEAbsent S :=
  ⟨cantorFiber_effective_implies_CEAbsent p q hpq S,
    fun h=>(compact_common_enumerable_iff_boxes p q hpq _ (cantorFiber_compact S)
      ⟨_,cantorFiber_endpoint_lo S⟩ (cantorFiber_proper S)).mpr
      (CEAbsent_implies_cantorFiber_boxes S h)⟩

theorem cantorFiber_axiomatizable_iff_CEAbsent (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (S : Set Nat) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=cantorFiberTheory p q S) ↔ CEAbsent S :=
  (compact_common_axiomatizable_iff_enumerable p q (cantorFiber S)
    ⟨_,cantorFiber_endpoint_lo S⟩).trans (cantorFiber_enumerable_iff_CEAbsent p q hpq S)


#print axioms cantorFiber_kernel_eq
#print axioms CEAbsent_kernel_iff
#print axioms CEBoxAvoid_kernel_iff
#print axioms CEAbsent_implies_cantorFiber_boxes
#print axioms cantorFiber_enumerable_iff_CEAbsent
#print axioms cantorFiber_axiomatizable_iff_CEAbsent
end
end ATG.GuardedResourcePrograms
