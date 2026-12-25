import GuardedPowerBoxEnumeration
import GuardedFiniteComplete

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Intrinsic exact characterization for *any* nonempty compact proper
family. No choice of bounding rectangle, no upper-set hypothesis. -/
theorem compact_common_enumerable_iff_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty) (hP : ∀ u∈A,properPoint u) :
    GodelEnumerable (compactCommon p q A) ↔ CEBoxAvoid A :=
  ⟨common_enumeration_recovers_boxes p q hpq A hP,
    compact_common_godelEnumerable_of_boxes p q hpq A hA hn hP⟩

theorem compact_common_axiomatizable_iff_enumerable (p q : Nat)
    (A : Set ResourcePoint) (hn : A.Nonempty) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      GodelEnumerable (compactCommon p q A) := by
  constructor
  · rintro ⟨T,hT,hEq⟩
    exact hEq ▸ actual_syntactic_enum T hT
  · intro h
    exact ⟨compactCommon p q A,h,common_self_axiomatizes p q A hn⟩

theorem compact_common_axiomatizable_iff_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty) (hP : ∀ u∈A,properPoint u) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEBoxAvoid A :=
  (compact_common_axiomatizable_iff_enumerable p q A hn).trans
    (compact_common_enumerable_iff_boxes p q hpq A hA hn hP)

theorem compact_common_enumerable_iff_rect (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hU : relativeUpper R.region A) :
    GodelEnumerable (compactCommon p q A) ↔ CEOpenRectCover R.region A :=
  (compact_common_axiomatizable_iff_enumerable p q A hn).symm.trans
    (compact_effective_rect_exact p q hpq R A hA hn hU)

#print axioms compact_common_enumerable_iff_boxes
#print axioms compact_common_axiomatizable_iff_enumerable
#print axioms compact_common_axiomatizable_iff_boxes
#print axioms compact_common_enumerable_iff_rect
end
end ATG.GuardedResourcePrograms
