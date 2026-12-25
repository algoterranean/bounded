import GuardedActualCatalan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ATG.PaperIIICatalan
open ATGPaperIII ATGPaperIII.Intervals
noncomputable section

/-- Zero-based indexed fiber: i is the minimum right endpoint, j the
maximum left endpoint, as in the manuscript's one-based indexing. -/
def HasProfile {n : Nat} (x : NonemptyEndpoints n) (i j : Nat) : Prop :=
  i∈x.val.R ∧ j∈x.val.L ∧ (∀ r∈x.val.R,i≤r) ∧ (∀ l∈x.val.L,l≤j)

abbrev ProfileFiber (n i j : Nat) := {x : NonemptyEndpoints n // HasProfile x i j}

noncomputable instance (n i j : Nat) : Fintype (ProfileFiber n i j) := Fintype.ofFinite _

theorem profile_bounds {n i j : Nat} (x : ProfileFiber n i j) : i<n ∧ j<n :=
  ⟨x.val.val.Rbound i x.property.1,x.val.val.Lbound j x.property.2.1⟩

theorem profile_unique {n i j i' j' : Nat} {x : NonemptyEndpoints n}
    (h : HasProfile x i j) (h' : HasProfile x i' j') : i=i' ∧ j=j' :=
  ⟨le_antisymm (h.2.2.1 i' h'.1) (h'.2.2.1 i h.1),
    le_antisymm (h'.2.2.2 j h.2.1) (h.2.2.2 j' h'.2.1)⟩

theorem profile_exists {n : Nat} (x : NonemptyEndpoints n) : ∃ i j, HasProfile x i j := by
  have hn : x.val.R≠[] := by
    intro h
    apply x.property
    have he := x.val.matchLR.length_eq
    rw [h] at he
    exact List.length_eq_zero_iff.mp he
  let R:=x.val.R.toFinset
  let L:=x.val.L.toFinset
  have hr : R.Nonempty := by simpa [R,Finset.nonempty_iff_ne_empty] using hn
  have hl : L.Nonempty := by simpa [L,Finset.nonempty_iff_ne_empty] using x.property
  refine ⟨R.min' hr,L.max' hl,?_,?_,?_,?_⟩
  · simpa [R] using R.min'_mem hr
  · simpa [L] using L.max'_mem hl
  · intro r h
    exact R.min'_le r (by simpa [R] using h)
  · intro l h
    exact L.le_max' l (by simpa [L] using h)

/-- Every pair of indices occurs, even when the two extrema cross. -/
theorem profile_realized {n i j : Nat} (hi:i<n) (hj:j<n) : Nonempty (ProfileFiber n i j) := by
  by_cases h : j ≤ i
  · let e : Endpoints n := ⟨[j],[i],by simp,by simp,by simpa using hj,by simpa using hi,
      List.Forall₂.cons h List.Forall₂.nil⟩
    exact ⟨⟨⟨e,by simp [e]⟩,by simp [HasProfile,e]⟩⟩
  · have hlt : i<j := by omega
    let e : Endpoints n := ⟨[i,j],[i,j],by simp [hlt],by simp [hlt],
      by intro k hk; simp at hk; rcases hk with rfl|rfl <;> assumption,
      by intro k hk; simp at hk; rcases hk with rfl|rfl <;> assumption,
      List.Forall₂.cons le_rfl (List.Forall₂.cons le_rfl List.Forall₂.nil)⟩
    exact ⟨⟨⟨e,by simp [e]⟩,by simp [HasProfile,e,hlt.le]⟩⟩

theorem profile_index_set (n : Nat) :
    {u : Nat×Nat | Nonempty (ProfileFiber n u.1 u.2)} =
      {u | u.1<n ∧ u.2<n} := by
  ext u
  constructor
  · rintro ⟨x⟩
    exact profile_bounds x
  · rintro ⟨h1,h2⟩
    exact profile_realized h1 h2

/-- The exact number of distinct attained index pairs is n². -/
theorem profile_number (n : Nat) :
    Fintype.card (Fin n × Fin n) = n^2 := by simp [pow_two]

end
end ATG.PaperIIICatalan

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.PaperIIICatalan
noncomputable section

/-- Actual closed theorem sets having the specified profile, transported
by the checked native-grid antichain normal-form injectivity. -/
def actualGridProfileSet (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j : Nat) : Set Theory :=
  Set.range (fun x : ProfileFiber n i j => actualMeet (actualGridPoints p q hpq) (toIntervals n x.val))

theorem actualGridProfile_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j : Nat) : Function.Injective
    (fun x : ProfileFiber n i j => actualMeet (actualGridPoints p q hpq) (toIntervals n x.val)) := by
  intro x y h
  apply Subtype.ext
  exact (intervalsEquiv n).injective (actualMeet_injective (actualGridPoints p q hpq)
    (fun _ _=>Iff.rfl) n h)

noncomputable def actualGridProfileFintype (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j : Nat) : Fintype (actualGridProfileSet p q hpq n i j) :=
  Fintype.ofEquiv _ (Equiv.ofInjective _ (actualGridProfile_injective p q hpq n i j))

theorem actualGridProfile_card (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j : Nat) :
    @Fintype.card _ (actualGridProfileFintype p q hpq n i j) = Fintype.card (ProfileFiber n i j) := by
  exact (@Fintype.card_congr (ProfileFiber n i j) (actualGridProfileSet p q hpq n i j)
    inferInstance (actualGridProfileFintype p q hpq n i j)
    (Equiv.ofInjective _ (actualGridProfile_injective p q hpq n i j))).symm

theorem actualGridProfile_realized (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j : Nat} (hi:i<n) (hj:j<n) : (actualGridProfileSet p q hpq n i j).Nonempty := by
  obtain ⟨x⟩:=profile_realized hi hj
  exact ⟨_,⟨x,rfl⟩⟩

end
end ATG.GuardedResourcePrograms

#print axioms ATG.PaperIIICatalan.profile_bounds
#print axioms ATG.PaperIIICatalan.profile_unique
#print axioms ATG.PaperIIICatalan.profile_exists
#print axioms ATG.PaperIIICatalan.profile_realized
#print axioms ATG.PaperIIICatalan.profile_index_set
#print axioms ATG.PaperIIICatalan.profile_number
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_injective
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_card
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_realized
