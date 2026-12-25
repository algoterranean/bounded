import GuardedFiniteEnumeration

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

theorem common_self_axiomatizes (p q : Nat) (A : Set ResourcePoint) (hne:A.Nonempty) :
    syntacticClosed (compactCommon p q A)=compactCommon p q A := by
  funext z
  apply propext
  constructor
  · rintro ⟨hz,hd⟩ u hu
    exact ⟨hz,derives_replace (fun w hw=>(hw u hu).2) hd⟩
  · intro h
    obtain ⟨u,hu⟩:=hne
    exact ⟨(h u hu).1,.axiomOf h⟩

/-- Actual alternate c.e. axiomatizability of a finite nonempty
irredundant antichain. Necessity uses the explicit syntactic proof
enumeration interface; sufficiency uses the separate exact point
enumerability property, instantiated below by ordinary FOL
completeness plus effective semantic consequence enumeration. -/
theorem finite_antichain_axiomatizable_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hEnum : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T))
    (hPoint : ∀ v : ResourcePoint,properPoint v→CEParetoCut v.1→CEParetoCut v.2→
      GodelEnumerable (mixedPointTheory p q v)) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  constructor
  · rintro ⟨T,he,hsyn⟩
    exact finite_antichain_cuts_recov p q hpq u hu hs ht (hsyn ▸ hEnum T he)
  · intro h
    have he: GodelEnumerable (compactCommon p q (Set.range u)) :=
      (finite_antichain_effective_iff_of_point_enum p q hpq u hu hs ht hPoint).mpr h
    exact ⟨_,he,common_self_axiomatizes p q _ ⟨u 0,⟨0,rfl⟩⟩⟩

#print axioms common_self_axiomatizes
#print axioms finite_antichain_axiomatizable_iff
end
end ATG.GuardedResourcePrograms
