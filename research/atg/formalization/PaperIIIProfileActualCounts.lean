import PaperIIIProfileSeparated
import PaperIIIProfileDP

set_option linter.unnecessarySeqFocus false
namespace ATG.PaperIIICatalan
open Finset
noncomputable section

theorem profile_extreme_all {n : Nat} (hn:0<n) :
    Fintype.card (ProfileFiber n 0 (n-1))=catalan (n-1) := by
  rcases n with _|n
  · omega
  rcases n with _|n
  · have h:=profile_separated_card (n:=1) (i:=0) (j:=0) (by decide) (by decide) (by decide)
    simpa using h
  · simpa [show n+1+1-1=n+1 by omega] using profile_extreme_card n

theorem choices_at_most_four (i j u d : Nat) : (choices i j u d).card≤4 := by
  have h:=Finset.card_le_univ (choices i j u d)
  simpa [Pair] using h

theorem nextBal_bound (d : Nat) (p : Pair) : nextBal d p≤d+1 := by
  rcases p with ⟨l,r⟩
  cases l <;> cases r <;> simp [nextBal,lbit,rbit] <;> omega

/-- At a reachable prefix u the nonnegative balance d≤u. Every next row
transition remains within that triangular state table, which lies inside
the (n+1)×(n+1) rectangle; each cell has at most four additions. -/
theorem dp_reachable_bound (u d : Nat) (p : Pair) (h:d≤u) : nextBal d p≤u+1 :=
  (nextBal_bound d p).trans (by omega)

theorem dp_table_size (n : Nat) : Fintype.card (Fin (n+1)×Fin (n+1))=(n+1)^2 := by
  simp [pow_two]

theorem dp_table_addition_bound (n i j : Nat) :
    (∑ p : Fin (n+1)×Fin (n+1),(choices i j p.1.val p.2.val).card)≤4*(n+1)^2 := by
  calc
    _ ≤ ∑ _p : Fin (n+1)×Fin (n+1),4 := Finset.sum_le_sum (fun p _=>choices_at_most_four i j p.1.val p.2.val)
    _ = _ := by simp [pow_two,Nat.mul_comm]

end
end ATG.PaperIIICatalan

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIII ATGPaperIII.Intervals ATG.PaperIIICatalan
noncomputable section

theorem profile_left_endpoint {n i j : Nat} (x : ProfileFiber n i j) :
    (∃ u∈(toIntervals n x.val).val,u.l=j) ∧
      ∀ u∈(toIntervals n x.val).val,u.l≤j := by
  have he:=zip_left _ _ x.val.val.matchLR
  change ((toIntervals n x.val).val.map Interval.l)=x.val.val.L at he
  constructor
  · have h:=x.property.2.1
    rw [←he,List.mem_map] at h
    exact h
  · intro u hu
    apply x.property.2.2.2
    rw [←he]
    exact List.mem_map_of_mem hu

theorem profile_right_endpoint {n i j : Nat} (x : ProfileFiber n i j) :
    (∃ u∈(toIntervals n x.val).val,u.r=i) ∧
      ∀ u∈(toIntervals n x.val).val,i≤u.r := by
  have he:=zip_right _ _ x.val.val.matchLR
  change ((toIntervals n x.val).val.map Interval.r)=x.val.val.R at he
  constructor
  · have h:=x.property.1
    rw [←he,List.mem_map] at h
    exact h
  · intro u hu
    apply x.property.2.2.1
    rw [←he]
    exact List.mem_map_of_mem hu

theorem actualGridProfile_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j : Nat} (x : ProfileFiber n i j) (k a d : Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    actualMeet (actualGridPoints p q hpq) (toIntervals n x.val)
      (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<1-gridRate j := by
  have hp:=profile_left_endpoint x
  constructor
  · intro h
    obtain ⟨u,hu,hu'⟩:=hp.1
    have hh := (closedTwoPrime_first_spectrum p q hpq k (gridLeft_pos u)
      (gridLeft_lt u).le (gridLeft_pos u).le ha hd had).mp (h u hu).2
    simpa [gridLeft,hu'] using hh
  · intro h u hu
    have hm : 1-gridRate j≤gridLeft u := by
      unfold gridLeft
      linarith [gridRate_strict.monotone (hp.2 u hu)]
    exact ⟨universalClose_closed _,(closedTwoPrime_first_spectrum p q hpq k (gridLeft_pos u)
      (gridLeft_lt u).le (gridLeft_pos u).le ha hd had).mpr (h.trans_le hm)⟩

theorem actualGridProfile_second_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j : Nat} (x : ProfileFiber n i j) (k a d : Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    actualMeet (actualGridPoints p q hpq) (toIntervals n x.val)
      (universalClose (guardedNativeGrant a d (q^(k+1)))) ↔ rate a d<gridRate i := by
  have hp:=profile_right_endpoint x
  constructor
  · intro h
    obtain ⟨u,hu,hu'⟩:=hp.1
    have hh := (closedTwoPrime_second_spectrum p q hpq k (gridRight_pos u)
      (gridRight_lt u).le (gridRight_pos u).le ha hd had).mp (h u hu).2
    simpa [gridRight,hu'] using hh
  · intro h u hu
    have hm : gridRate i≤gridRight u := gridRate_strict.monotone (hp.2 u hu)
    exact ⟨universalClose_closed _,(closedTwoPrime_second_spectrum p q hpq k (gridRight_pos u)
      (gridRight_lt u).le (gridRight_pos u).le ha hd had).mpr (h.trans_le hm)⟩

/-- Exact separated, extreme, and general DP counts of actual distinct
deductive theories in one attained pair of resource cuts. -/
theorem actualGridProfile_separated_card (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j : Nat} (hi:i<n) (hj:j<n) (h:j ≤ i) :
    @Fintype.card _ (actualGridProfileFintype p q hpq n i j)=(n-i-1+j).choose j :=
  (actualGridProfile_card p q hpq n i j).trans (profile_separated_card hi hj h)

theorem actualGridProfile_extreme_card (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (hn:0<n) :
    @Fintype.card _ (actualGridProfileFintype p q hpq n 0 (n-1))=catalan (n-1) :=
  (actualGridProfile_card p q hpq n 0 (n-1)).trans (profile_extreme_all hn)

theorem actualGridProfile_DP_card (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j : Nat} (hi:i<n) (hj:j<n) :
    @Fintype.card _ (actualGridProfileFintype p q hpq n i j)=fiberDP i j 0 n 0 :=
  (actualGridProfile_card p q hpq n i j).trans (profile_DP_exact hi hj)


theorem actualGridProfile_nonempty_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j : Nat) : (actualGridProfileSet p q hpq n i j).Nonempty ↔ i<n ∧ j<n := by
  constructor
  · rintro ⟨z,x,hx⟩
    exact profile_bounds x
  · rintro ⟨hi,hj⟩
    exact actualGridProfile_realized p q hpq hi hj

theorem actualGridProfile_partition (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n : Nat) (z : Theory) :
    z∈literalGridExprSet p q hpq n ↔ ∃ i j,z∈actualGridProfileSet p q hpq n i j := by
  rw [actual_grid_normal_forms p q hpq n]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,j,h⟩:=profile_exists (fromIntervals n x)
    refine ⟨i,j,⟨⟨fromIntervals n x,h⟩,?_⟩⟩
    change actualMeet (actualGridPoints p q hpq) (toIntervals n (fromIntervals n x))=
      actualMeet (actualGridPoints p q hpq) x
    rw [show toIntervals n (fromIntervals n x)=x from (intervalsEquiv n).right_inv x]
  · rintro ⟨i,j,x,rfl⟩
    exact ⟨toIntervals n x.val,rfl⟩

theorem actualGridProfile_unique (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j i' j' : Nat} {z : Theory}
    (h:z∈actualGridProfileSet p q hpq n i j) (h':z∈actualGridProfileSet p q hpq n i' j') :
    i=i' ∧ j=j' := by
  obtain ⟨x,hx⟩:=h
  obtain ⟨y,hy⟩:=h'
  have he:= (intervalsEquiv n).injective (actualMeet_injective (actualGridPoints p q hpq)
    (fun _ _=>Iff.rfl) n (hx.trans hy.symm))
  have hY : HasProfile x.val i' j' := he.symm ▸ y.property
  exact profile_unique x.property hY

def actualGridProfileIndex (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n : Nat) := {u : Nat×Nat // (actualGridProfileSet p q hpq n u.1 u.2).Nonempty}

def actualGridProfileIndexEquiv (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n : Nat) : actualGridProfileIndex p q hpq n ≃ Fin n×Fin n where
  toFun u := ⟨⟨u.val.1,((actualGridProfile_nonempty_iff p q hpq n _ _).mp u.property).1⟩,
    ⟨u.val.2,((actualGridProfile_nonempty_iff p q hpq n _ _).mp u.property).2⟩⟩
  invFun u := ⟨(u.1.val,u.2.val),actualGridProfile_realized p q hpq u.1.isLt u.2.isLt⟩
  left_inv u := Subtype.ext rfl
  right_inv u := by cases u; rfl

noncomputable def actualGridProfileIndexFintype (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n : Nat) : Fintype (actualGridProfileIndex p q hpq n) :=
  Fintype.ofEquiv _ (actualGridProfileIndexEquiv p q hpq n).symm

theorem actualGridProfile_number (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n : Nat) : @Fintype.card _ (actualGridProfileIndexFintype p q hpq n)=n^2 :=
  (@Fintype.card_congr _ _ (actualGridProfileIndexFintype p q hpq n) inferInstance
    (actualGridProfileIndexEquiv p q hpq n)).trans (profile_number n)

end
end ATG.GuardedResourcePrograms

#print axioms ATG.PaperIIICatalan.profile_extreme_all
#print axioms ATG.PaperIIICatalan.choices_at_most_four
#print axioms ATG.PaperIIICatalan.nextBal_bound
#print axioms ATG.PaperIIICatalan.dp_reachable_bound
#print axioms ATG.PaperIIICatalan.dp_table_size
#print axioms ATG.PaperIIICatalan.dp_table_addition_bound
#print axioms ATG.GuardedResourcePrograms.profile_left_endpoint
#print axioms ATG.GuardedResourcePrograms.profile_right_endpoint
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_first_spectrum
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_second_spectrum
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_separated_card
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_extreme_card
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_DP_card
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_nonempty_iff
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_partition
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_unique
#print axioms ATG.GuardedResourcePrograms.actualGridProfile_number
