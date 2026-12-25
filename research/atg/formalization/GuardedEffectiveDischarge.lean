import GuardedActualProofEnumeration
import GuardedOrdinaryRectCover
import GuardedFiniteComplete

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

theorem compact_effective_lower_necessity (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper R.region A)
    (h : ∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) :
    CEOpenLowerCover R.region A := by
  obtain ⟨T,hT,hEq⟩:=h
  have he:=actual_syntactic_enum T hT
  rw [hEq] at he
  exact common_enumeration_open_cover p q hpq _ A hA hAn hU (rationalRect_proper R) he

theorem compact_effective_lower_of_complete (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper R.region A)
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenLowerCover R.region A :=
  compact_effective_lower_iff p q hpq R A hA hAn hU hComplete actual_syntactic_enum

theorem compact_effective_rect_of_complete (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper R.region A)
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenRectCover R.region A :=
  compact_effective_rect_iff p q hpq R A hA hAn hU hComplete actual_syntactic_enum

theorem finite_antichain_axiomatizable_necessity (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (h : ∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q (Set.range u)) :
    ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  obtain ⟨T,he,hsyn⟩:=h
  exact finite_antichain_cuts_recov p q hpq u hu hs ht (hsyn ▸ actual_syntactic_enum T he)

theorem finite_antichain_axiomatizable_of_complete (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 :=
  finite_antichain_axiomatizable_iff_of_logic p q hpq u hu hs ht actual_syntactic_enum hComplete

#print axioms compact_effective_lower_necessity
#print axioms compact_effective_rect_of_complete
#print axioms finite_antichain_axiomatizable_necessity
#print axioms finite_antichain_axiomatizable_of_complete
end
end ATG.GuardedResourcePrograms
